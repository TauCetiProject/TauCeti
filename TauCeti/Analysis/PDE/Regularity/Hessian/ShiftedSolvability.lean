/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.Regularity.Hessian.IntegrabilityGain
import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.MeasureTheory.Function.Lp.Trace
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Solvability and integrability gain for Krylov's shifted whole-space equation

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, and let `1 < p < ∞`. This file proves that there is `λ₀ > 0` such that for every
`μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` the equation

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere in `ℝ^{n+1}`

has exactly one strong solution `u ∈ W^{2,p}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO`). Together with the
a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`,

`μ ‖u‖_{Lᵖ} + √μ ‖∇u‖_{Lᵖ} + ‖D²u‖_{Lᵖ} ≤ C ‖f‖_{Lᵖ}`,

this is Krylov's whole-space theorem for `1 < p < ∞`: for `μ` above both thresholds,
`u ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u` is a bijection from `W^{2,p}(ℝ^{n+1})` onto `Lᵖ(ℝ^{n+1})` whose inverse
obeys the estimate.

The solutions for different exponents agree. For `1 < p, r < ∞` there is `λ₀ > 0` such that for
every `μ ≥ λ₀`, a strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` with
`f ∈ Lʳ(ℝ^{n+1})` lies in `W^{2,r}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_exists_wkp_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO`).
Without the shift this is the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation: a strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with
`u, f ∈ Lʳ(ℝ^{n+1})` lies in `W^{2,r}(ℝ^{n+1})`
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`). For coefficients uniformly
close to a constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`; coefficients of
vanishing mean oscillation are close to constants only in mean, so the solution operator of `Δ - μ`
alone does not give a contraction.

## The argument

* **The segment.** The coefficients `aₜ = t a + (1 - t) I`, `t ∈ [0, 1]`, are uniformly elliptic
  with the constants `min λ 1` and `max Λ 1`, and have vanishing mean oscillation. So the a priori
  estimate holds for each of them with one constant `C`, above a threshold `λ₀(t)` that depends on
  `t` through the radius below which the mean oscillation of `aₜ` is small.
* **One threshold.** The operators `Lₜ u = ∑ᵢⱼ (aₜ)ᵢⱼ ∂ᵢ∂ⱼu - μ u` satisfy
  `Lₜ u - Lₛ u = (t - s) ∑ᵢⱼ (aᵢⱼ - δᵢⱼ) ∂ᵢ∂ⱼu`, which is at most `K |t - s| ‖D²u‖`. The a priori
  estimate controls `‖D²u‖` by `C ‖Lₜ u‖` with no factor of `μ`, so for
  `|s - t| < 1 / (2 (C K + 1))` the estimate passes from `t` to `s` with the constant `2 C`, at
  every `μ ≥ λ₀(t)`: the radius does not depend on `μ`. Finitely many such neighbourhoods
  cover `[0, 1]`, and the largest of their thresholds serves the whole segment.
* **The method of continuity.** For `μ ≥ 1` this bounds the `W^{2,p}` norm of `u` by `2 C ‖Lₜ u‖`
  uniformly in `t`. At `t = 0` the operator is `Δ - μ`, which is onto
  (`TauCeti.Wkp.smul_valueL_sub_laplacianL_surjective`), so the method of continuity
  (`IsPreconnected.surjective_iff_of_forall_norm_le`) makes `L₁` onto, and the bound makes it
  injective.
* **Agreement across exponents.** At `t = 0` the solution of `Δw - μ w = g` in every `Lˢ` is
  `-G_μ ⋆ g`, convolution with the heat resolvent kernel
  (`TauCeti.Wkp.heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq`), so the
  solutions in `W^{2,p}` and `W^{2,r}` agree whenever the data agree. If they agree at `t`, they
  agree at every `s` with `C K |s - t| ≤ 1 / 2`: the solution `w` of `Lₛ w = g` is the fixed point
  of `z ↦ Lₜ⁻¹ (g - (Lₛ - Lₜ) z)`, a contraction of `W^{2,p}` and of `W^{2,r}` with constant
  `1 / 2`, and the two contractions preserve almost everywhere equality of values, because almost
  everywhere equal values have almost everywhere equal weak Hessians. Their fixed points therefore
  have almost everywhere equal values (`TauCeti.value_ae_eq_of_contractingWith`). Finitely many
  such steps cross `[0, 1]`.

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (integrability gain).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped Convolution ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The segment from the identity to `a` -/

section Segment

variable {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- The coefficients `t a + (1 - t) I`, `0 ≤ t ≤ 1`, are uniformly elliptic with the constants
`min λ 1` and `max Λ 1`. -/
private theorem uniformlyEllipticOn_smul_add_one_sub_smul_one {lam Lam t : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) (ht : t ∈ Icc (0 : ℝ) 1) :
    UniformlyEllipticOn univ (fun x => t • a x + (1 - t) • 1) (min lam 1) (max Lam 1) := by
  have hone : UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ (Fin (n + 1)) =>
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (min lam 1) (max Lam 1) := by
    simpa using uniformlyEllipticOn_const_smul_one (n := Fin (n + 1)) univ (c := 1)
      (lt_min hell.pos one_pos) (min_le_right _ _) (le_max_right _ _)
  exact (hell.mono_constants (lt_min hell.pos one_pos) (min_le_left _ _)
    (le_max_left _ _)).smul_add_one_sub_smul hone (χ := fun _ => t) (fun _ => ht)
    (fun x hx => absurd (mem_univ x) hx)

/-- The coefficients `t a + (1 - t) I` have vanishing mean oscillation when `a` has. -/
private theorem memVMO_smul_add_one_sub_smul_one
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) (t : ℝ) :
    MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ)
      (t • a x + (1 - t) • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume := by
  have hone : MemVMO (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => (1 - t) •
      toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) volume := memVMO_const _
  refine ((hvmo.const_smul t).add hone).congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]

/-- **Contraction with a uniformly elliptic field is a bounded operator.** If `a` is almost
everywhere strongly measurable and uniformly elliptic, then `G ↦ (x ↦ contraction (a x) (G x))` is
a bounded operator from the `Lᵖ` fields of endomorphisms of `ℝ^{n+1}` to `Lᵖ(ℝ^{n+1})`. -/
private theorem exists_continuousLinearMap_contraction_of_uniformlyEllipticOn {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ R : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
      ∀ G, ∀ᵐ x, R G x = contraction (a x) (G x) := by
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_traceCLM_comp (p := p)
    (A := fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) (Λ := Lam)
    (aestronglyMeasurable_toEuclideanCLM_iff.2 ha).restrict
    (ae_of_all _ fun x => by
      rw [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]
      exact hell.opNorm_matrixBilinearForm_le (mem_univ x))
  refine ⟨R, fun G => ?_⟩
  have h := hR G
  rw [Measure.ae_restrict_coe_opens_top] at h
  filter_upwards [h] with x hx
  rw [hx, contraction_apply_eq_traceCLM]

/-- **The operators along the segment.** There are bounded operators `T t`, `t ∈ ℝ`, on the `Lᵖ`
fields of endomorphisms of `ℝ^{n+1}`, Lipschitz in `t`, with `T t G` the contraction of `G` with
the coefficients `t a + (1 - t) I`. -/
private theorem exists_lipschitz_contraction_smul_add_one_sub_smul_one {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ (T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) (K : ℝ), 0 ≤ K ∧ Continuous T ∧
      (∀ s t G, ‖T s G - T t G‖ ≤ K * |s - t| * ‖G‖) ∧
      ∀ t G, ∀ᵐ x, T t G x = contraction (t • a x + (1 - t) • 1) (G x) := by
  obtain ⟨R₀, hR₀⟩ := exists_continuousLinearMap_contraction_of_uniformlyEllipticOn (p := p)
    aestronglyMeasurable_const (uniformlyEllipticOn_const_one_one univ)
  obtain ⟨R₁, hR₁⟩ := exists_continuousLinearMap_contraction_of_uniformlyEllipticOn (p := p) ha hell
  refine ⟨fun t => R₀ + t • (R₁ - R₀), ‖R₁ - R₀‖, (R₁ - R₀).opNorm_nonneg,
    continuous_const.add (continuous_id.smul continuous_const), fun s t G => ?_, fun t G => ?_⟩
  · have h : (R₀ + s • (R₁ - R₀)) G - (R₀ + t • (R₁ - R₀)) G = (s - t) • (R₁ - R₀) G := by
      rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, sub_smul]
      abel
    rw [h, norm_smul, Real.norm_eq_abs, mul_comm ‖R₁ - R₀‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((R₁ - R₀).le_opNorm G) (abs_nonneg _)
  · filter_upwards [hR₀ G, hR₁ G,
      (Lp.coeFn_add (R₀ G) ((t • (R₁ - R₀)) G)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top,
      (Lp.coeFn_smul t ((R₁ - R₀) G)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top,
      (Lp.coeFn_sub (R₁ G) (R₀ G)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
      with x h₀ h₁ h₂ h₃ h₄
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply] at h₂ h₃ ⊢
    simp only [h₂, h₃, h₄, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h₀, h₁, contraction_add,
      contraction_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

end Segment

/-! ### One threshold for the whole segment -/

/-- **One threshold for the whole segment.** Let `T t`, `t ∈ [0, 1]`, be operators on the `Lᵖ`
fields of endomorphisms of `ℝ^{n+1}` with `‖T s G - T t G‖ ≤ K |s - t| ‖G‖`. Suppose that for each
`t ∈ [0, 1]` the shifted estimate

`μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖T t (D²u) - μ u‖`

holds on `W^{2,p}(ℝ^{n+1})` for every `μ` above a threshold depending on `t`. Then one threshold
serves every `t ∈ [0, 1]`, with the constant `2 C`. -/
private theorem exists_forall_mul_norm_add_le_of_forall_mem_Icc {C K : ℝ} (hC : 0 ≤ C)
    (hK : 0 ≤ K)
    {T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ s t G, ‖T s G - T t G‖ ≤ K * |s - t| * ‖G‖)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ lam₀ : ℝ, ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖T t (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u‖) :
    ∃ lam₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤
            2 * C * ‖T t (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u‖ := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ lam₀ : ℝ, ∀ t ∈ S, ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤
            2 * C * ‖T t (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u‖)
    ⟨0, fun _ h => h.elim⟩ (fun _ _ hST ⟨lam₀, h⟩ => ⟨lam₀, fun t ht => h t (hST ht)⟩)
    (fun _ _ ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ => ⟨max lam₁ lam₂, fun t ht μ hμ => ht.elim
      (fun ht => h₁ t ht μ ((le_max_left _ _).trans hμ))
      (fun ht => h₂ t ht μ ((le_max_right _ _).trans hμ))⟩) fun t ht => ?_
  obtain ⟨lam₀, hlam₀⟩ := h t ht
  -- Within `1 / (2 (C K + 1))` of `t`, the change of operator is absorbed by the Hessian term.
  set ε := (2 * (C * K + 1))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hCKε : C * K * ε ≤ 1 / 2 := by
    rw [hε, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC hK]
  refine ⟨Metric.ball t ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε0), max lam₀ 0,
    fun s hs μ hμ u => ?_⟩
  have hμ0 : 0 ≤ μ := (le_max_right _ _).trans hμ
  set X := μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
    ‖Wkp.iteratedGradient 1 u‖
  have hDX : ‖Wkp.iteratedGradient 1 u‖ ≤ X := by
    have := mul_nonneg hμ0 (norm_nonneg (Wkp.value 2 u))
    have := mul_nonneg (Real.sqrt_nonneg μ)
      (norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
    linarith
  have hst : |t - s| ≤ ε := by
    rw [abs_sub_comm]
    exact (Metric.mem_ball.1 hs).le
  -- `‖T t D²u - μ u‖ ≤ ‖T s D²u - μ u‖ + K |t - s| ‖D²u‖`.
  have htri : ‖T t (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u‖ ≤
      ‖T s (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u‖ +
        K * |t - s| * ‖Wkp.iteratedGradient 1 u‖ := by
    refine (norm_le_norm_add_norm_sub' _ (T s (Wkp.iteratedGradient 1 u) -
      μ • Wkp.value 2 u)).trans ?_
    rw [sub_sub_sub_cancel_right]
    gcongr
    exact hT t s _
  have hX := (hlam₀ μ ((le_max_left _ _).trans hμ) u).trans
    (mul_le_mul_of_nonneg_left htri hC)
  have hsmall : C * (K * |t - s| * ‖Wkp.iteratedGradient 1 u‖) ≤ X / 2 := by
    calc C * (K * |t - s| * ‖Wkp.iteratedGradient 1 u‖)
        ≤ C * (K * ε * X) := by gcongr
      _ = C * K * ε * X := by ring
      _ ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hCKε ((norm_nonneg _).trans hDX)
      _ = X / 2 := by ring
  linarith

/-! ### The method of continuity from `Δ - μ` -/

/-- **`Δ - μ` is onto.** If `T` contracts the `Lᵖ` fields of endomorphisms of `ℝ^{n+1}` with the
identity, that is, takes their trace, then for `μ > 0` every `f ∈ Lᵖ(ℝ^{n+1})` is
`T (D²w) - μ w` for some `w ∈ W^{2,p}(ℝ^{n+1})`. -/
private theorem exists_eq_sub_smul_value_of_contraction_one (hp : 1 < p) (hp_top : p ≠ ⊤)
    {T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ G, ∀ᵐ x, T G x = contraction 1 (G x)) {μ : ℝ} (hμ : 0 < μ)
    (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
      T (Wkp.iteratedGradient 1 w) - μ • Wkp.value 2 w = f := by
  obtain ⟨w, hw⟩ := Wkp.smul_valueL_sub_laplacianL_surjective hp hp_top hμ (-f)
  refine ⟨w, Lp.ext ?_⟩
  have hf := Lp.coeFn_neg f
  rw [← hw] at hf
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at hf ⊢
  filter_upwards [hf, Wkp.smul_valueL_sub_laplacianL_ae μ w, hT (Wkp.iteratedGradient 1 w),
    (Lp.coeFn_sub (T (Wkp.iteratedGradient 1 w)) (μ • Wkp.value 2 w)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top,
    (Lp.coeFn_smul μ (Wkp.value 2 w)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₂, Pi.neg_apply] at h₁
  simp only [h₄, Pi.sub_apply, h₅, Pi.smul_apply, h₃, contraction_one, traceCLM_apply,
    smul_eq_mul]
  linarith

/-- The operator `u ↦ T (D²u) - μ u` from `W^{2,p}(ℝ^{n+1})` to `Lᵖ(ℝ^{n+1})`, for an operator
`T` on the `Lᵖ` fields of endomorphisms of `ℝ^{n+1}`. -/
private def shiftedL
    (T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
    (μ : ℝ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) :=
  T.comp (Wkp.iteratedGradientL 1) - μ • Wkp.valueL 2

/-- The defining formula of `shiftedL`. -/
private theorem shiftedL_apply
    (T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
    (μ : ℝ) (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2) :
    shiftedL T μ u = T (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u := by
  rw [shiftedL, _root_.sub_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    Wkp.iteratedGradientL_apply, Wkp.valueL_apply]

/-- If `T` contracts with the coefficients `c`, then `T (D²u) - μ u` is represented by
`x ↦ ∑ᵢⱼ cᵢⱼ(x) ∂ᵢ∂ⱼu(x) - μ u(x)`. -/
private theorem shiftedL_ae
    {c : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ G, ∀ᵐ x, T G x = contraction (c x) (G x)) (μ : ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2) :
    ∀ᵐ x, shiftedL T μ u x =
      contraction (c x) (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x := by
  filter_upwards [hT (Wkp.iteratedGradient 1 u), (Lp.coeFn_sub (T (Wkp.iteratedGradient 1 u))
      (μ • Wkp.value 2 u)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top,
    (Lp.coeFn_smul μ (Wkp.value 2 u)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
    with x h₁ h₂ h₃
  rw [shiftedL_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₁, smul_eq_mul]

/-- **The method of continuity from `Δ - μ`.** Let `T t`, `t ∈ [0, 1]`, be operators on the `Lᵖ`
fields of endomorphisms of `ℝ^{n+1}`, continuous in `t`, with `T 0` the contraction with the
identity. Let `μ ≥ 1`, and suppose that

`μ ‖u‖ + √μ ‖∇u‖ + ‖D²u‖ ≤ C ‖T t (D²u) - μ u‖`

for every `t ∈ [0, 1]` and `u ∈ W^{2,p}(ℝ^{n+1})`. Then for every `t ∈ [0, 1]` the operator
`u ↦ T t (D²u) - μ u` is onto `Lᵖ(ℝ^{n+1})`, and it bounds the `W^{2,p}` norm:
`‖u‖ ≤ C ‖T t (D²u) - μ u‖`. -/
private theorem forall_mem_Icc_norm_le_and_surjective (hp : 1 < p) (hp_top : p ≠ ⊤)
    {T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hTc : Continuous T) (hT₀ : ∀ G, ∀ᵐ x, T 0 G x = contraction 1 (G x)) {μ C : ℝ}
    (hμ : 1 ≤ μ)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        μ * ‖Wkp.value 2 u‖ + √μ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          ‖Wkp.iteratedGradient 1 u‖ ≤ C * ‖T t (Wkp.iteratedGradient 1 u) - μ • Wkp.value 2 u‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ u, ‖u‖ ≤ C * ‖shiftedL (T t) μ u‖) ∧
      Function.Surjective (shiftedL (T t) μ) := by
  have hLc : Continuous fun t => shiftedL (T t) μ :=
    (hTc.clm_comp continuous_const).sub continuous_const
  -- For `μ ≥ 1` the estimate bounds the `W^{2,p}` norm, uniformly in `t`.
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ ≤ C * ‖shiftedL (T t) μ u‖ := fun t ht u => by
    rw [shiftedL_apply]
    refine le_trans ?_ (hest t ht u)
    have h₁ := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
    have h₂ := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 u)
    rw [Wkp.lowerOrder_zero, Wkp.value_lowerOrder_one] at h₂
    have h₃ := le_mul_of_one_le_left (norm_nonneg (Wkp.value 2 u)) hμ
    have h₄ := le_mul_of_one_le_left (norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
      (Real.one_le_sqrt.2 hμ)
    linarith
  -- `T 0 (D²u) - μ u = Δu - μ u` is onto, hence so is every `T t (D²u) - μ u`.
  refine fun t ht => ⟨hnorm t ht, (isPreconnected_Icc.surjective_iff_of_forall_norm_le
    hLc.continuousOn hnorm (left_mem_Icc.2 zero_le_one) ht).1 fun g => ?_⟩
  obtain ⟨w, hw⟩ := exists_eq_sub_smul_value_of_contraction_one hp hp_top hT₀
    (zero_lt_one.trans_le hμ) g
  exact ⟨w, (shiftedL_apply _ μ w).trans hw⟩

/-- **The segment from `Δ - μ` to the shifted operator.** Let `1 < p < ∞` and let `a` be uniformly
elliptic with vanishing mean oscillation. There are operators `T t` on the `Lᵖ` fields of
endomorphisms of `ℝ^{n+1}`, Lipschitz in `t`, with `T t G` the contraction of `G` with the
coefficients `t a + (1 - t) I`, and constants `C ≥ 0` and `λ₀ > 0`, such that for every `μ ≥ λ₀`
and `t ∈ [0, 1]` the operator `u ↦ T t (D²u) - μ u` is onto `Lᵖ(ℝ^{n+1})` with
`‖u‖ ≤ C ‖T t (D²u) - μ u‖` on `W^{2,p}(ℝ^{n+1})`. -/
private theorem exists_segment_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ (T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) (K C lam₀ : ℝ),
      0 ≤ K ∧ 0 ≤ C ∧ 0 < lam₀ ∧ (∀ s t G, ‖T s G - T t G‖ ≤ K * |s - t| * ‖G‖) ∧
      (∀ t G, ∀ᵐ x, T t G x = contraction (t • a x + (1 - t) • 1) (G x)) ∧
      ∀ μ : ℝ, lam₀ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ u, ‖u‖ ≤ C * ‖shiftedL (T t) μ u‖) ∧ Function.Surjective (shiftedL (T t) μ) := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨T, K, hK, hTc, hT, hTa⟩ :=
    exists_lipschitz_contraction_smul_add_one_sub_smul_one (p := p) ha hell
  -- One threshold and one constant for the whole segment.
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨lam₀, hest⟩ := exists_forall_mul_norm_add_le_of_forall_mem_Icc C.coe_nonneg hK hT
    fun t ht => by
      obtain ⟨lam₁, -, h⟩ := hC (memVMO_smul_add_one_sub_smul_one hvmo t)
        (uniformlyEllipticOn_smul_add_one_sub_smul_one hell ht)
      refine ⟨lam₁, fun μ hμ u => h μ hμ u _ ?_⟩
      filter_upwards [shiftedL_ae (hTa t) μ u] with x hx
      rw [← shiftedL_apply, hx, contraction_apply]
  refine ⟨T, K, 2 * C, max lam₀ 1, hK, by positivity, lt_max_of_lt_right one_pos, hT, hTa,
    fun μ hμ => forall_mem_Icc_norm_le_and_surjective hp hp_top hTc
      (fun G => by simpa only [zero_smul, sub_zero, one_smul, zero_add] using hTa 0 G)
      ((le_max_right _ _).trans hμ) fun t ht u => hest t ht μ ((le_max_left _ _).trans hμ) u⟩

/-! ### Solvability -/

/-- **Krylov's shifted whole-space equation is uniquely solvable in `W^{2,p}`.** Let `1 < p < ∞`,
and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for every
`μ ≥ λ₀` and every `f ∈ Lᵖ(ℝ^{n+1})` there is exactly one `u ∈ W^{2,p}(ℝ^{n+1})` with

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere.

The solution satisfies the a priori estimate
`TauCeti.PDE.exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO`
once `μ` is also above the threshold of that estimate. -/
theorem exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))),
        ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
          ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  obtain ⟨T, _, _, lam₀, -, -, hlam₀, -, hTa, hT⟩ := exists_segment_of_memVMO hp hp_top hvmo hell
  refine ⟨lam₀, hlam₀, fun μ hμ f => ?_⟩
  obtain ⟨hnorm, hsurj⟩ := hT μ hμ 1 (right_mem_Icc.2 zero_le_one)
  have hiff : ∀ v, (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        shiftedL (T 1) μ v = f := fun v => by
    rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    have h := shiftedL_ae (hTa 1) μ v
    simp only [one_smul, sub_self, zero_smul, add_zero, contraction_apply] at h
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> filter_upwards [h, h'] with x hx hx'
    · rw [hx, hx']
    · rw [← hx, hx']
  obtain ⟨u, hu⟩ := hsurj f
  refine ⟨u, (hiff u).2 hu, fun v hv => ?_⟩
  have h := hnorm (v - u)
  rw [map_sub, (hiff v).1 hv, hu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-! ### Integrability gain -/

section IntegrabilityGain

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- Solutions of `T (D²w) - μ w = g` in `W^{2,p}(ℝ^{n+1})` and in `W^{2,r}(ℝ^{n+1})` with almost
everywhere equal data `g` have almost everywhere equal values. -/
private def ValuesAgree
    (Tp : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
    (Tr : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
    (μ : ℝ) : Prop :=
  ∀ (w₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
    (w₂ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
    (shiftedL Tp μ w₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] shiftedL Tr μ w₂ →
    (Wkp.value 2 w₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w₂

/-- For `T` the contraction with the identity, the value of `w ∈ W^{2,p}(ℝ^{n+1})` is
`G_μ ⋆ (μ w - tr D²w) = -G_μ ⋆ (T (D²w) - μ w)`, the heat resolvent kernel `G_μ` applied to the
data of `Δw - μ w`. -/
private theorem value_ae_eq_heatResolventKernel_convolution_neg_shiftedL (hp_top : p ≠ ⊤)
    {T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ G, ∀ᵐ x, T G x = contraction 1 (G x)) {μ : ℝ} (hμ : 0 < μ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2) :
    (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
      heatResolventKernel μ ⋆ -(shiftedL T μ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
  have hdata : (((μ • Wkp.valueL 2 - Wkp.valueL 0 ∘L Wkp.laplacianL 0 :
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2 →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) w :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) =ᵐ[volume]
      -(shiftedL T μ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    filter_upwards [Wkp.smul_valueL_sub_laplacianL_ae μ w, shiftedL_ae hT μ w] with x h₁ h₂
    rw [h₁, Pi.neg_apply, h₂, contraction_one, traceCLM_apply]
    ring
  rw [← convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hdata]
  exact (Wkp.heatResolventKernel_convolution_smul_valueL_sub_laplacianL_ae_eq hp_top hμ w).symm

/-- **The values agree for `Δ - μ`.** On every `Lˢ` the solution of `Δw - μ w = g` is
`-G_μ ⋆ g`, with the same heat resolvent kernel `G_μ`. -/
private theorem valuesAgree_of_contraction_one (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤)
    {Tp : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {Tr : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hTp : ∀ G, ∀ᵐ x, Tp G x = contraction 1 (G x))
    (hTr : ∀ G, ∀ᵐ x, Tr G x = contraction 1 (G x)) {μ : ℝ} (hμ : 0 < μ) :
    ValuesAgree Tp Tr μ := fun w₁ w₂ h => by
  have h₁ := value_ae_eq_heatResolventKernel_convolution_neg_shiftedL hp_top hTp hμ w₁
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) h.neg] at h₁
  exact h₁.trans (value_ae_eq_heatResolventKernel_convolution_neg_shiftedL hr_top hTr hμ w₂).symm

/-- **The fixed-point map of one step.** Let `T₀` and `T₁` be operators on the `Lˢ` fields of
endomorphisms of `ℝ^{n+1}` with `‖T₁ G - T₀ G‖ ≤ K ‖G‖`, and suppose that `u ↦ T₀ (D²u) - μ u` is
onto `Lˢ(ℝ^{n+1})` with `‖u‖ ≤ C ‖T₀ (D²u) - μ u‖`, where `C K ≤ 1 / 2`. For `w ∈ W^{2,s}(ℝ^{n+1})`
the map sending `z` to the solution `Φ z` of

`T₀ (D²(Φ z)) - μ Φ z = T₁ (D²w) - μ w - (T₁ - T₀) (D²z)`

is a contraction of `W^{2,s}(ℝ^{n+1})` with constant `1 / 2`, and `w` is its fixed point. -/
private theorem contractingWith_surjInv_and_isFixedPt {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {T₀ T₁ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) s
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ s ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {K C μ : ℝ} (hK0 : 0 ≤ K) (hC : 0 ≤ C) (hK : ∀ G, ‖T₁ G - T₀ G‖ ≤ K * ‖G‖)
    (hnorm : ∀ u, ‖u‖ ≤ C * ‖shiftedL T₀ μ u‖) (hs : Function.Surjective (shiftedL T₀ μ))
    (hCK : C * K ≤ 2⁻¹) (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2) :
    ContractingWith 2⁻¹ (fun z => Function.surjInv hs
      (shiftedL T₁ μ w - (T₁ - T₀) (Wkp.iteratedGradient 1 z))) ∧
    Function.IsFixedPt (fun z => Function.surjInv hs
      (shiftedL T₁ μ w - (T₁ - T₀) (Wkp.iteratedGradient 1 z))) w := by
  -- `T₁ (D²u) - μ u` is `T₀ (D²u) - μ u` plus `(T₁ - T₀) (D²u)`.
  have hsplit : ∀ u, shiftedL T₁ μ u = shiftedL T₀ μ u + (T₁ - T₀) (Wkp.iteratedGradient 1 u) :=
    fun u => by
      rw [shiftedL_apply, shiftedL_apply, _root_.sub_apply]
      abel
  refine ⟨⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    refine (hnorm _).trans ?_
    rw [map_sub, Function.surjInv_eq hs, Function.surjInv_eq hs, sub_sub_sub_cancel_left,
      ← map_sub, ← Wkp.iteratedGradient_sub]
    calc C * ‖(T₁ - T₀) (Wkp.iteratedGradient 1 (z' - z))‖
        ≤ C * (K * ‖Wkp.iteratedGradient 1 (z' - z)‖) := by
          rw [_root_.sub_apply]
          exact mul_le_mul_of_nonneg_left (hK _) hC
      _ ≤ C * (K * ‖z - z'‖) := by
          rw [← norm_neg (z - z'), neg_sub]
          gcongr
          exact Wkp.norm_iteratedGradient_le 1 _
      _ = C * K * ‖z - z'‖ := by ring
      _ ≤ 2⁻¹ * ‖z - z'‖ := mul_le_mul_of_nonneg_right hCK (norm_nonneg _)
      _ = _ := by norm_num
  · -- Both `Φ w` and `w` solve `T₀ (D²u) - μ u = T₀ (D²w) - μ w`.
    have hdata : shiftedL T₁ μ w - (T₁ - T₀) (Wkp.iteratedGradient 1 w) = shiftedL T₀ μ w := by
      rw [hsplit, add_sub_cancel_right]
    simp only [Function.IsFixedPt, hdata]
    have h := hnorm (Function.surjInv hs (shiftedL T₀ μ w) - w)
    rw [map_sub, Function.surjInv_eq hs, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **One step along the segment.** Let `Tp t` and `Tr t` be operators on the `Lᵖ` and `Lʳ` fields
of endomorphisms of `ℝ^{n+1}` that agree almost everywhere on almost everywhere equal fields, and
let the operators at `t` be onto with the bounds `Cp` and `Cr`. If the values of the solutions
agree for the operators at `t`, they agree at every `s` with `Cp ‖Tp s - Tp t‖ ≤ 1 / 2` and
`Cr ‖Tr s - Tr t‖ ≤ 1 / 2`: each solution at `s` is the fixed point of a contraction built from
the solution operator at `t`, and the two contractions preserve almost everywhere equality of
values. -/
private theorem valuesAgree_of_valuesAgree
    {Tp : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {Tr : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ t (G₁ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
        (G₂ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
      (G₁ : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume] G₂ →
      (Tp t G₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Tr t G₂)
    {Kp Kr Cp Cr μ s t : ℝ} (hKp0 : 0 ≤ Kp) (hKr0 : 0 ≤ Kr) (hCp : 0 ≤ Cp) (hCr : 0 ≤ Cr)
    (hKp : ∀ G, ‖Tp s G - Tp t G‖ ≤ Kp * ‖G‖) (hKr : ∀ G, ‖Tr s G - Tr t G‖ ≤ Kr * ‖G‖)
    (hnp : ∀ u, ‖u‖ ≤ Cp * ‖shiftedL (Tp t) μ u‖)
    (hnr : ∀ u, ‖u‖ ≤ Cr * ‖shiftedL (Tr t) μ u‖)
    (hsp : Function.Surjective (shiftedL (Tp t) μ))
    (hsr : Function.Surjective (shiftedL (Tr t) μ))
    (hCKp : Cp * Kp ≤ 2⁻¹) (hCKr : Cr * Kr ≤ 2⁻¹) (h : ValuesAgree (Tp t) (Tr t) μ) :
    ValuesAgree (Tp s) (Tr s) μ := fun w₁ w₂ hw => by
  obtain ⟨hΦp, hw₁⟩ := contractingWith_surjInv_and_isFixedPt hKp0 hCp hKp hnp hsp hCKp w₁
  obtain ⟨hΦr, hw₂⟩ := contractingWith_surjInv_and_isFixedPt hKr0 hCr hKr hnr hsr hCKr w₂
  refine value_ae_eq_of_contractingWith hΦp hΦr (fun z₁ z₂ hz => h _ _ ?_) hw₁ hw₂
  -- The data of the two solutions agree almost everywhere.
  have hD : (Wkp.iteratedGradient 1 z₁ : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
        Wkp.iteratedGradient 1 z₂ := by
    rw [← Measure.ae_restrict_coe_opens_top] at hz ⊢
    exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz
  rw [Function.surjInv_eq hsp, Function.surjInv_eq hsr]
  filter_upwards [(Lp.coeFn_sub (shiftedL (Tp s) μ w₁) ((Tp s - Tp t)
      (Wkp.iteratedGradient 1 z₁))).filter_mono Measure.ae_le_ae_restrict_coe_opens_top,
    (Lp.coeFn_sub (shiftedL (Tr s) μ w₂) ((Tr s - Tr t)
      (Wkp.iteratedGradient 1 z₂))).filter_mono Measure.ae_le_ae_restrict_coe_opens_top,
    (Lp.coeFn_sub (Tp s (Wkp.iteratedGradient 1 z₁)) (Tp t (Wkp.iteratedGradient 1 z₁))).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top,
    (Lp.coeFn_sub (Tr s (Wkp.iteratedGradient 1 z₂)) (Tr t (Wkp.iteratedGradient 1 z₂))).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top,
    hw, hT s _ _ hD, hT t _ _ hD] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, _root_.sub_apply, _root_.sub_apply, h₃, h₄,
    Pi.sub_apply, Pi.sub_apply, h₅, h₆, h₇]

/-- **Along the whole segment.** If the operators `Tp t` and `Tr t`, `t ∈ [0, 1]`, are Lipschitz
in `t`, onto with uniform bounds, and agree almost everywhere on almost everywhere equal fields,
and the values of the solutions agree at `t = 0`, then they agree at `t = 1`. The segment is
crossed in `N` steps of length `1 / N`, each short enough for the fixed-point step. -/
private theorem valuesAgree_one
    {Tp : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {Tr : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ t (G₁ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
        (G₂ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
      (G₁ : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume] G₂ →
      (Tp t G₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Tr t G₂)
    {Kp Kr Cp Cr μ : ℝ} (hKp0 : 0 ≤ Kp) (hKr0 : 0 ≤ Kr) (hCp : 0 ≤ Cp) (hCr : 0 ≤ Cr)
    (hKp : ∀ s t G, ‖Tp s G - Tp t G‖ ≤ Kp * |s - t| * ‖G‖)
    (hKr : ∀ s t G, ‖Tr s G - Tr t G‖ ≤ Kr * |s - t| * ‖G‖)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, (∀ u, ‖u‖ ≤ Cp * ‖shiftedL (Tp t) μ u‖) ∧
      Function.Surjective (shiftedL (Tp t) μ))
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (∀ u, ‖u‖ ≤ Cr * ‖shiftedL (Tr t) μ u‖) ∧
      Function.Surjective (shiftedL (Tr t) μ))
    (h₀ : ValuesAgree (Tp 0) (Tr 0) μ) : ValuesAgree (Tp 1) (Tr 1) μ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (Cp * Kp + Cr * Kr))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  -- A step of length `1 / N` is short enough at both exponents.
  have hstep : ∀ {C K : ℝ}, C * K ≤ Cp * Kp + Cr * Kr → C * (K * (1 / N)) ≤ 2⁻¹ :=
    fun {C K} hle => by
      rw [← mul_assoc, ← div_eq_mul_one_div, div_le_iff₀ hN0]
      linarith
  have key : ∀ k : ℕ, k ≤ N → ValuesAgree (Tp (k / N)) (Tr (k / N)) μ := by
    intro k
    induction k with
    | zero => intro _; simpa using h₀
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Nat.le_succ k).trans hk
      have ht : (k / N : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN0).2 hk'⟩
      have hst : |((k + 1 : ℕ) : ℝ) / N - k / N| = 1 / N := by
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
      refine valuesAgree_of_valuesAgree hT (by positivity) (by positivity) hCp hCr
        (Kp := Kp * (1 / N)) (Kr := Kr * (1 / N))
        (fun G => ?_) (fun G => ?_) (hp _ ht).1 (hr _ ht).1 (hp _ ht).2 (hr _ ht).2
        (hstep (by nlinarith [mul_nonneg hCr hKr0])) (hstep (by nlinarith [mul_nonneg hCp hKp0]))
        (ih (by omega))
      · simpa only [hst] using hKp (((k + 1 : ℕ) : ℝ) / N) (k / N) G
      · simpa only [hst] using hKr (((k + 1 : ℕ) : ℝ) / N) (k / N) G
  simpa only [div_self hN0.ne'] using key N le_rfl

/-- **Integrability gain for Krylov's shifted equation.** Let `1 < p, r < ∞` and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric nor
continuous in general, whose operators `a(x)` have vanishing mean oscillation. Then there is
`λ₀ > 0` such that for every `μ ≥ λ₀`, every strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere, with `f ∈ Lʳ(ℝ^{n+1})`,

lies in `W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and the
weak Hessians of `u` and `v` agree almost everywhere. In other words the solution operators of
`TauCeti.PDE.exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO` for the exponents `p`
and `r` agree on `Lᵖ ∩ Lʳ`. No integrability of `u` beyond `W^{2,p}` is assumed. -/
theorem exists_forall_exists_wkp_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), MemLp f r volume →
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨Tp, Kp, Cp, lp, hKp, hCp, hlp, hLp, hTp, hgp⟩ :=
    exists_segment_of_memVMO hp hp_top hvmo hell
  obtain ⟨Tr, Kr, Cr, lr, hKr, hCr, -, hLr, hTr, hgr⟩ :=
    exists_segment_of_memVMO hr hr_top hvmo hell
  refine ⟨max lp lr, lt_max_of_lt_left hlp, fun μ hμ u f hf heq => ?_⟩
  have hμp : lp ≤ μ := (le_max_left _ _).trans hμ
  have hμr : lr ≤ μ := (le_max_right _ _).trans hμ
  -- The operators at the two exponents contract with the same coefficients.
  have hT : ∀ t (G₁ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
      (G₂ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
      (G₁ : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume] G₂ →
      (Tp t G₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Tr t G₂ := fun t G₁ G₂ hG => by
    filter_upwards [hTp t G₁, hTr t G₂, hG] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have h₁ := valuesAgree_one hT hKp hKr hCp hCr hLp hLr (hgp μ hμp) (hgr μ hμr)
    (valuesAgree_of_contraction_one hp_top hr_top
      (fun G => by simpa only [zero_smul, sub_zero, one_smul, zero_add] using hTp 0 G)
      (fun G => by simpa only [zero_smul, sub_zero, one_smul, zero_add] using hTr 0 G)
      (hlp.trans_le hμp))
  -- Solve the equation in `W^{2,r}`.
  have hf' : MemLp f r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) := hf.mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := ((hgr μ hμr) 1 (right_mem_Icc.2 zero_le_one)).2 (hf'.toLp f)
  have hval : (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 v := by
    refine h₁ u v ?_
    have hfv : (hf'.toLp f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] f := by
      rw [← Measure.ae_restrict_coe_opens_top]
      exact hf'.coeFn_toLp
    rw [hv]
    filter_upwards [shiftedL_ae (hTp 1) μ u, heq, hfv] with x h₁ h₂ h₃
    rw [h₁, h₃]
    simpa only [one_smul, sub_self, zero_smul, add_zero, contraction_apply] using h₂
  refine ⟨v, hval.symm, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top] at hval ⊢
  exact (Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hval).symm

/-- **Integrability gain for coefficients of vanishing mean oscillation** (the counterpart of
Gilbarg–Trudinger, Lemma 9.16, on the whole space). Let `1 < p, r < ∞` and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric nor
continuous in general, whose operators `a(x)` have vanishing mean oscillation. Let
`u ∈ W^{2,p}(ℝ^{n+1})` solve

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere, where `u, f ∈ Lʳ(ℝ^{n+1})`.

Then `u ∈ W^{2,r}(ℝ^{n+1})`: its value is the value of an element `v` of `W^{2,r}(ℝ^{n+1})`, and
the weak Hessians of `u` and `v` agree almost everywhere. For coefficients uniformly close to a
constant elliptic operator this is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : MemLp f r volume)
    (hur : MemLp (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) r volume)
    (heq : ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u ∧
      (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume]
        Wkp.iteratedGradient 1 u := by
  obtain ⟨lam₀, -, h⟩ :=
    exists_forall_exists_wkp_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO hp hp_top hr
      hr_top hvmo hell
  refine h lam₀ le_rfl u _ (hf.sub (hur.const_mul lam₀)) ?_
  filter_upwards [heq] with x hx
  rw [hx, Pi.sub_apply]

end IntegrabilityGain

end PDE

end TauCeti
