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
import TauCeti.Analysis.PDE.Regularity.Hessian.Resolvent
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.FixedPoint
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.MeasureTheory.Function.Lp.Trace
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Solvability and regularity of Krylov's shifted whole-space equation in `W^{2,p}`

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

These inverses agree across exponents. For `1 < p, r < ∞` there is `λ₀ > 0` such that for
`μ ≥ λ₀`, solutions `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` of the same equation are
equal almost everywhere
(`TauCeti.PDE.exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO`). So the
equation improves integrability: if `u ∈ W^{2,p}(ℝ^{n+1})` and `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u ∈ L^r`, then
`u ∈ W^{2,r}(ℝ^{n+1})`
(`TauCeti.PDE.exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO`). The a
priori estimate alone gives no such conclusion, since it assumes `u ∈ W^{2,r}`. A local strong
solution multiplied by a cutoff solves the shifted equation on the whole space, with the
lower-order terms of the cutoff on the right, which is the form in which this regularity applies
to local solutions.

Without the shift this is the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation: a strong solution `u ∈ W^{2,p}(ℝ^{n+1})` of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` with
`u, f ∈ Lʳ(ℝ^{n+1})` lies in `W^{2,r}(ℝ^{n+1})`, with the same weak Hessian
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
* **Agreement across exponents.** At `t = 0` the solutions in `W^{2,p}` and in `W^{2,r}` agree,
  since both are convolutions with the heat resolvent kernel
  (`TauCeti.Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq`). If they agree at `t` and
  `C K |t - s| ≤ 1 / 2`, then a solution of `Lₛ v = g` is the fixed point of the contraction
  `z ↦ Lₜ⁻¹ (g + (Lₜ - Lₛ) z)`, since `‖(Lₜ - Lₛ) z‖ ≤ K |t - s| ‖z‖`. The contractions in
  `W^{2,p}` and in `W^{2,r}` preserve agreement, since equal values have equal weak Hessians
  (`TauCeti.Wkp.iteratedGradient_ae_eq_of_value_ae_eq`), so their fixed points agree
  (`TauCeti.Wkp.value_ae_eq_of_contractingWith`). The segment `[0, 1]` is connected, so agreement
  reaches `t = 1` (`TauCeti.Wkp.value_ae_eq_of_lineMap_ae_eq`, applied to the operators
  `u ↦ T t (D²u) - μ u`, which are affine in `t`).

## References

* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations **32** (2007), 453–475, Theorem 2.6.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and Lemma 9.16 (agreement of solutions across exponents
  by the same iterates, for continuous coefficients).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open Matrix

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The segment from the identity to `a` -/

section Segment

variable {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- The coefficients `t a + (1 - t) I`, `0 ≤ t ≤ 1`, are uniformly elliptic with the constants
`min λ 1` and `max Λ 1`. -/
theorem uniformlyEllipticOn_smul_add_one_sub_smul_one {lam Lam t : ℝ}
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
theorem memVMO_smul_add_one_sub_smul_one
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
fields of endomorphisms of `ℝ^{n+1}`, Lipschitz in `t` and affine in `t`, with `T t G` the
contraction of `G` with the coefficients `t a + (1 - t) I`. -/
private theorem exists_lipschitz_contraction_smul_add_one_sub_smul_one {lam Lam : ℝ}
    (ha : AEStronglyMeasurable a volume) (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ (T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) (K : ℝ), 0 ≤ K ∧ Continuous T ∧
      (∀ s t G, ‖T s G - T t G‖ ≤ K * |s - t| * ‖G‖) ∧
      (∀ t, T t = AffineMap.lineMap (T 0) (T 1) t) ∧
      ∀ t G, ∀ᵐ x, T t G x = contraction (t • a x + (1 - t) • 1) (G x) := by
  obtain ⟨R₀, hR₀⟩ := exists_continuousLinearMap_contraction_of_uniformlyEllipticOn (p := p)
    aestronglyMeasurable_const (uniformlyEllipticOn_const_one_one univ)
  obtain ⟨R₁, hR₁⟩ := exists_continuousLinearMap_contraction_of_uniformlyEllipticOn (p := p) ha hell
  refine ⟨fun t => R₀ + t • (R₁ - R₀), ‖R₁ - R₀‖, (R₁ - R₀).opNorm_nonneg,
    continuous_const.add (continuous_id.smul continuous_const), fun s t G => ?_,
    fun t => by simp only [AffineMap.lineMap_apply_module']; module, fun t G => ?_⟩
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
  refine exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc hC hK (fun u => norm_nonneg _)
    (fun μ hμ u => le_add_of_nonneg_left (add_nonneg (by positivity) (by positivity)))
    (fun s t μ u => ?_) h
  -- `‖T t D²u - μ u‖ ≤ ‖T s D²u - μ u‖ + K |t - s| ‖D²u‖`.
  refine (norm_le_norm_add_norm_sub' _ (T s (Wkp.iteratedGradient 1 u) -
    μ • Wkp.value 2 u)).trans ?_
  rw [sub_sub_sub_cancel_right]
  gcongr
  exact hT t s _

/-! ### The operators `T (D²u) - μ u` -/

/-- The operator `u ↦ T (D²u) - μ u` from `W^{2,p}(ℝ^{n+1})` to `Lᵖ(ℝ^{n+1})`, for an operator `T`
from the `Lᵖ` fields of endomorphisms of `ℝ^{n+1}` to `Lᵖ(ℝ^{n+1})`. -/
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

/-- The defining formula of `shiftedL`, pointwise almost everywhere. -/
private theorem coeFn_shiftedL
    (T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
    (μ : ℝ) (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2) :
    (shiftedL T μ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
      fun x => T (Wkp.iteratedGradient 1 u) x - μ * Wkp.value 2 u x := by
  filter_upwards [(Lp.coeFn_sub (T (Wkp.iteratedGradient 1 u)) (μ • Wkp.value 2 u)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top,
    (Lp.coeFn_smul μ (Wkp.value 2 u)).filter_mono Measure.ae_le_ae_restrict_coe_opens_top]
    with x h₁ h₂
  rw [shiftedL_apply, h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]

/-- If `T t G` is the contraction of `G` with `t a + (1 - t) I`, then `T t (D²u) - μ u` is
`∑ᵢⱼ (t a + (1 - t) I)ᵢⱼ ∂ᵢ∂ⱼu - μ u` almost everywhere. -/
private theorem ae_sum_mul_inner_sub_mul_eq_shiftedL
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hTa : ∀ t G, ∀ᵐ x, T t G x = contraction (t • a x + (1 - t) • 1) (G x)) (t μ : ℝ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2) :
    ∀ᵐ x, ∑ i, ∑ j, (t • a x + (1 - t) • 1) i j * ⟪Wkp.iteratedGradient 1 u x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
        shiftedL (T t) μ u x := by
  filter_upwards [hTa t (Wkp.iteratedGradient 1 u), coeFn_shiftedL (T t) μ u] with x h₁ h₂
  rw [h₂, h₁, contraction_apply]

/-- `T ↦ T (D²·) - μ` is affine: it maps the segment from `T₀` to `T₁` to the segment from
`T₀ (D²·) - μ` to `T₁ (D²·) - μ`. -/
private theorem shiftedL_lineMap
    (T₀ T₁ : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
    (μ t : ℝ) :
    shiftedL (AffineMap.lineMap T₀ T₁ t) μ =
      AffineMap.lineMap (shiftedL T₀ μ) (shiftedL T₁ μ) t := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [shiftedL_apply, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  simp only [_root_.add_apply, _root_.smul_apply]
  rw [shiftedL_apply T₀ μ u, shiftedL_apply T₁ μ u]
  module

/-! ### The method of continuity from `Δ - μ` -/

/-- **`Δ - μ` is onto.** If `T` contracts the `Lᵖ` fields of endomorphisms of `ℝ^{n+1}` with the
identity, that is, takes their trace, then for `μ > 0` every `f ∈ Lᵖ(ℝ^{n+1})` is
`T (D²w) - μ w` for some `w ∈ W^{2,p}(ℝ^{n+1})`. -/
private theorem surjective_shiftedL_of_contraction_one (hp : 1 < p) (hp_top : p ≠ ⊤)
    {T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ G, ∀ᵐ x, T G x = contraction 1 (G x)) {μ : ℝ} (hμ : 0 < μ) :
    Function.Surjective (shiftedL T μ) := by
  intro f
  obtain ⟨w, hw⟩ := Wkp.smul_valueL_sub_laplacianL_surjective hp hp_top hμ (-f)
  refine ⟨w, Lp.ext ?_⟩
  have hf := Lp.coeFn_neg f
  rw [← hw] at hf
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at hf ⊢
  filter_upwards [hf, Wkp.smul_valueL_sub_laplacianL_ae μ w, hT (Wkp.iteratedGradient 1 w),
    coeFn_shiftedL T μ w] with x h₁ h₂ h₃ h₄
  rw [h₂, Pi.neg_apply] at h₁
  rw [h₄, h₃, contraction_one, traceCLM_apply]
  linarith

/-- **Unique solvability along the segment.** Let `T t`, `t ∈ [0, 1]`, be operators on the `Lᵖ`
fields of endomorphisms of `ℝ^{n+1}`, continuous in `t`, with `T 0` the contraction with the
identity and `T 1 (D²u) = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu`. If `μ > 0` and `‖u‖ ≤ C ‖T t (D²u) - μ u‖` for every
`t ∈ [0, 1]` and `u ∈ W^{2,p}(ℝ^{n+1})`, then for every `f ∈ Lᵖ(ℝ^{n+1})` the equation
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` has exactly one solution `u ∈ W^{2,p}(ℝ^{n+1})`. -/
private theorem existsUnique_of_forall_mem_Icc (hp : 1 < p) (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hTc : Continuous T) (hT₀ : ∀ G, ∀ᵐ x, T 0 G x = contraction 1 (G x)) {μ C : ℝ}
    (hμ : 0 < μ)
    (hT₁ : ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
      ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = shiftedL (T 1) μ u x)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
      ‖u‖ ≤ C * ‖shiftedL (T t) μ u‖)
    (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
      ∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x := by
  have hiff : ∀ v, (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x
      (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 v x = f x) ↔
        shiftedL (T 1) μ v = f := fun v => by
    rw [Lp.ext_iff, Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, hT₁ v] with x hx hx'
    · rw [← hx', hx]
    · rw [hx', hx]
  -- `Δ - μ` is onto, hence so is `T 1 (D²·) - μ`, by the method of continuity.
  have hLc : Continuous fun t => shiftedL (T t) μ := by
    unfold shiftedL
    exact (hTc.clm_comp continuous_const).sub continuous_const
  obtain ⟨u, hu⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hLc.continuousOn hnorm
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1
    (surjective_shiftedL_of_contraction_one hp hp_top hT₀ hμ) f
  refine ⟨u, (hiff u).2 hu, fun v hv => ?_⟩
  have h := hnorm 1 (right_mem_Icc.2 zero_le_one) (v - u)
  rw [map_sub, (hiff v).1 hv, hu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The segment with one bound.** For `1 < p < ∞` and `a` uniformly elliptic with vanishing mean
oscillation there are operators `T t`, `t ∈ ℝ`, on the `Lᵖ` fields of endomorphisms of
`ℝ^{n+1}`, continuous, `K`-Lipschitz and affine in `t`, with `T t G` the contraction of `G` with
`t a + (1 - t) I`, and constants `C ≥ 0` and `λ₀ ≥ 1` such that `‖u‖ ≤ C ‖T t (D²u) - μ u‖` for
every `μ ≥ λ₀`, `t ∈ [0, 1]` and `u ∈ W^{2,p}(ℝ^{n+1})`. -/
private theorem exists_shiftedL_segment (hp : 1 < p) (hp_top : p ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ (T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))))
      (K C lam₀ : ℝ), 0 ≤ K ∧ 0 ≤ C ∧ 1 ≤ lam₀ ∧ Continuous T ∧
      (∀ s t G, ‖T s G - T t G‖ ≤ K * |s - t| * ‖G‖) ∧
      (∀ t, T t = AffineMap.lineMap (T 0) (T 1) t) ∧
      (∀ t G, ∀ᵐ x, T t G x = contraction (t • a x + (1 - t) • 1) (G x)) ∧
      ∀ μ : ℝ, lam₀ ≤ μ → ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2,
        ‖u‖ ≤ C * ‖shiftedL (T t) μ u‖ := by
  have ha : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨T, K, hK, hTc, hT, hTl, hTa⟩ :=
    exists_lipschitz_contraction_smul_add_one_sub_smul_one (p := p) ha hell
  -- One threshold and one constant for the whole segment.
  obtain ⟨C, hC⟩ :=
    exists_mul_norm_add_sqrt_mul_norm_add_norm_le_of_sum_mul_inner_sub_mul_eq_of_memVMO (n := n)
      hp hp_top (min lam 1) (max Lam 1)
  obtain ⟨lam₀, hest⟩ := exists_forall_mul_norm_add_le_of_forall_mem_Icc C.coe_nonneg hK hT
    fun t ht => by
      obtain ⟨lam₁, -, h⟩ := hC (memVMO_smul_add_one_sub_smul_one hvmo t)
        (uniformlyEllipticOn_smul_add_one_sub_smul_one hell ht)
      exact ⟨lam₁, fun μ hμ u =>
        (h μ hμ u _ (ae_sum_mul_inner_sub_mul_eq_shiftedL hTa t μ u)).trans
          (by rw [shiftedL_apply])⟩
  refine ⟨T, K, 2 * C, max lam₀ 1, hK, by positivity, le_max_right _ _, hTc, hT, hTl, hTa,
    fun μ hμ t ht u => ?_⟩
  rw [shiftedL_apply]
  exact (Wkp.norm_le_mul_norm_add_sqrt_mul_norm_add_norm ((le_max_right _ _).trans hμ) u).trans
    (hest t ht μ ((le_max_left _ _).trans hμ) u)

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
  obtain ⟨T, K, C, lam₀, -, -, hlam₀, hTc, -, -, hTa, hnorm⟩ :=
    exists_shiftedL_segment hp hp_top hvmo hell
  refine ⟨lam₀, zero_lt_one.trans_le hlam₀, fun μ hμ f => ?_⟩
  exact existsUnique_of_forall_mem_Icc hp hp_top hTc
    (fun G => by simpa only [zero_smul, sub_zero, one_smul, zero_add] using hTa 0 G)
    (zero_lt_one.trans_le (hlam₀.trans hμ))
    (fun u => by
      simpa only [one_smul, sub_self, zero_smul, add_zero] using
        ae_sum_mul_inner_sub_mul_eq_shiftedL hTa 1 μ u)
    (hnorm μ hμ) f

/-! ### Agreement of solutions across exponents -/

/-- If `T` is `K`-Lipschitz in the parameter, the ends of the segment `u ↦ T t (D²u) - μ u` differ
by at most `K ‖u‖`. -/
private theorem norm_shiftedL_one_sub_shiftedL_zero_le
    {T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {K : ℝ} (hK : 0 ≤ K) (hT : ∀ s t G, ‖T s G - T t G‖ ≤ K * |s - t| * ‖G‖) (μ : ℝ)
    (z : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2) :
    ‖shiftedL (T 1) μ z - shiftedL (T 0) μ z‖ ≤ K * ‖z‖ := by
  rw [shiftedL_apply, shiftedL_apply, sub_sub_sub_cancel_right]
  refine (hT 1 0 _).trans ?_
  rw [sub_zero, abs_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 z) hK

/-- If `T t` and `T' t` contract the fields of endomorphisms in `Lᵖ` and in `L^r` with the same
coefficients `t a + (1 - t) I`, then `T t (D²z₁) - μ z₁` and `T' t (D²z₂) - μ z₂` agree almost
everywhere when `z₁` and `z₂` do, since these have almost everywhere equal Hessians. -/
private theorem shiftedL_ae_eq_of_value_ae_eq {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {T : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {T' : ℝ → Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hTa : ∀ t G, ∀ᵐ x, T t G x = contraction (t • a x + (1 - t) • 1) (G x))
    (hT'a : ∀ t G, ∀ᵐ x, T' t G x = contraction (t • a x + (1 - t) • 1) (G x)) (t μ : ℝ)
    {z₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2}
    {z₂ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2}
    (hz : (Wkp.value 2 z₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[(volume : Measure
      (EuclideanSpace ℝ (Fin (n + 1)))).restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))]
      Wkp.value 2 z₂) :
    (shiftedL (T t) μ z₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[(volume : Measure
      (EuclideanSpace ℝ (Fin (n + 1)))).restrict (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))]
      shiftedL (T' t) μ z₂ := by
  have hG := Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hz
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at hz hG ⊢
  filter_upwards [hz, hG, hTa t (Wkp.iteratedGradient 1 z₁), hT'a t (Wkp.iteratedGradient 1 z₂),
    coeFn_shiftedL (T t) μ z₁, coeFn_shiftedL (T' t) μ z₂] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₅, h₆, h₃, h₄, h₁, h₂]

/-- **Agreement for `Δ - μ`.** If `T` and `T'` contract the fields of endomorphisms with the
identity in `Lᵖ` and in `L^r`, then solutions `v ∈ W^{2,p}` and `w ∈ W^{2,r}` of
`T (D²v) - μ v = T' (D²w) - μ w`, `μ > 0`, agree almost everywhere. -/
private theorem value_ae_eq_of_shiftedL_ae_eq_of_contraction_one {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤)
    {T : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) p
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    {T' : Lp (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) r
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
        Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hT : ∀ G, ∀ᵐ x, T G x = contraction 1 (G x)) (hT' : ∀ G, ∀ᵐ x, T' G x = contraction 1 (G x))
    {μ : ℝ} (hμ : 0 < μ) {v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2}
    {w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2}
    (h : (shiftedL T μ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] shiftedL T' μ w) :
    (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  refine Wkp.value_ae_eq_of_smul_value_sub_trace_ae_eq hp_top hr_top hμ ?_
  filter_upwards [h, hT (Wkp.iteratedGradient 1 v), hT' (Wkp.iteratedGradient 1 w),
    coeFn_shiftedL T μ v, coeFn_shiftedL T' μ w] with x hx h₁ h₂ h₃ h₄
  rw [h₃, h₄, h₁, h₂, contraction_one, traceCLM_apply, traceCLM_apply] at hx
  linarith

/-- **Solutions of Krylov's shifted equation agree across exponents.** Let `1 < p, r < ∞`, and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose
operators `a(x)` have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`,
if `u ∈ W^{2,p}(ℝ^{n+1})` and `w ∈ W^{2,r}(ℝ^{n+1})` satisfy

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` almost everywhere,

then `u = w` almost everywhere. -/
theorem exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x =
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 w x) →
        (Wkp.value 2 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 w := by
  obtain ⟨T, K₁, C₁, lam₁, hK₁, hC₁, hlam₁, -, hT, hTl, hTa, hnorm₁⟩ :=
    exists_shiftedL_segment hp hp_top hvmo hell
  obtain ⟨T', K₂, C₂, lam₂, hK₂, hC₂, -, -, hT', hT'l, hT'a, hnorm₂⟩ :=
    exists_shiftedL_segment hr hr_top hvmo hell
  refine ⟨max lam₁ lam₂, zero_lt_one.trans_le (hlam₁.trans (le_max_left _ _)),
    fun μ hμ u w h => ?_⟩
  have hμ0 : 0 < μ := zero_lt_one.trans_le (hlam₁.trans ((le_max_left _ _).trans hμ))
  -- The operators `T t (D²·) - μ` form the segment between `t = 0` and `t = 1`.
  have hL : ∀ t, shiftedL (T t) μ = AffineMap.lineMap (shiftedL (T 0) μ) (shiftedL (T 1) μ) t :=
    fun t => by rw [hTl t, shiftedL_lineMap]
  have hL' : ∀ t,
      shiftedL (T' t) μ = AffineMap.lineMap (shiftedL (T' 0) μ) (shiftedL (T' 1) μ) t :=
    fun t => by rw [hT'l t, shiftedL_lineMap]
  have hT₀ : ∀ G, ∀ᵐ x, T 0 G x = contraction 1 (G x) := fun G => by
    simpa only [zero_smul, sub_zero, one_smul, zero_add] using hTa 0 G
  have hT'₀ : ∀ G, ∀ᵐ x, T' 0 G x = contraction 1 (G x) := fun G => by
    simpa only [zero_smul, sub_zero, one_smul, zero_add] using hT'a 0 G
  have : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], CompleteSpace (⊤ : Submodule ℝ
      (Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ q 2)) :=
    completeSpace_coe_iff_isComplete.2 (by simpa using isComplete_univ)
  rw [← Measure.ae_restrict_coe_opens_top]
  refine Wkp.value_ae_eq_of_lineMap_ae_eq (M := ⊤) (M' := ⊤) (K := K₁ + K₂) (add_nonneg hC₁ hC₂)
    (fun τ z₁ z₂ hz => by
      rw [← hL τ, ← hL' τ]
      exact shiftedL_ae_eq_of_value_ae_eq hTa hT'a τ μ hz)
    (fun z => (norm_shiftedL_one_sub_shiftedL_zero_le hK₁ hT μ z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun z => (norm_shiftedL_one_sub_shiftedL_zero_le hK₂ hT' μ z).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun t ht v _ => by
      rw [← hL t]
      exact (hnorm₁ μ ((le_max_left _ _).trans hμ) t ht v).trans (by gcongr; linarith))
    (fun t ht v _ => by
      rw [← hL' t]
      exact (hnorm₂ μ ((le_max_right _ _).trans hμ) t ht v).trans (by gcongr; linarith))
    (fun g => ⟨_, trivial,
      (surjective_shiftedL_of_contraction_one hp hp_top hT₀ hμ0 g).choose_spec⟩)
    (fun g => ⟨_, trivial,
      (surjective_shiftedL_of_contraction_one hr hr_top hT'₀ hμ0 g).choose_spec⟩)
    (fun v _ w _ h₀ => by
      rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top] at h₀ ⊢
      exact value_ae_eq_of_shiftedL_ae_eq_of_contraction_one hp_top hr_top hT₀ hT'₀ hμ0 h₀)
    trivial trivial ?_
  rw [Filter.EventuallyEq, Measure.ae_restrict_coe_opens_top]
  filter_upwards [h, ae_sum_mul_inner_sub_mul_eq_shiftedL hTa 1 μ u,
    ae_sum_mul_inner_sub_mul_eq_shiftedL hT'a 1 μ w] with x hx h₁ h₂
  simp only [one_smul, sub_self, zero_smul, add_zero] at h₁ h₂
  rw [← h₁, ← h₂, hx]

/-- **`W^{2,r}` regularity for Krylov's shifted equation.** Let `1 < p, r < ∞`, and let `a` be a
coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, whose operators `a(x)`
have vanishing mean oscillation. Then there is `λ₀ > 0` such that for `μ ≥ λ₀`, if
`u ∈ W^{2,p}(ℝ^{n+1})` satisfies `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu - μ u = f` almost everywhere with
`f ∈ L^r(ℝ^{n+1})`, then `u ∈ W^{2,r}(ℝ^{n+1})`: some `w ∈ W^{2,r}(ℝ^{n+1})` equals `u` almost
everywhere. -/
theorem exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO (hp : 1 < p)
    (hp_top : p ≠ ⊤) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ μ : ℝ, lam₀ ≤ μ →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
        (f : Lp ℝ r ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))),
        (∀ᵐ x, ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ - μ * Wkp.value 2 u x = f x) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ r 2,
          (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] Wkp.value 2 u := by
  obtain ⟨lam₁, hlam₁, h₁⟩ :=
    exists_forall_value_ae_eq_of_sum_mul_inner_sub_mul_ae_eq_of_memVMO hp hp_top hr hr_top hvmo
      hell
  obtain ⟨lam₂, -, h₂⟩ := exists_forall_existsUnique_sum_mul_inner_sub_mul_eq_of_memVMO hr hr_top
    hvmo hell
  refine ⟨max lam₁ lam₂, lt_max_of_lt_left hlam₁, fun μ hμ u f hu => ?_⟩
  obtain ⟨w, hw, -⟩ := h₂ μ ((le_max_right _ _).trans hμ) f
  refine ⟨w, (h₁ μ ((le_max_left _ _).trans hμ) u w ?_).symm⟩
  filter_upwards [hu, hw] with x h₁ h₂
  rw [h₁, h₂]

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
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 1 < r) (hr_top : r ≠ ⊤) {lam Lam : ℝ}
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
    exists_forall_exists_value_ae_eq_of_sum_mul_inner_sub_mul_eq_of_memVMO hp hp_top hr hr_top
      hvmo hell
  have hg : MemLp (fun x => f x - lam₀ * Wkp.value 2 u x) r
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (hf.sub (hur.const_mul lam₀)).mono_measure Measure.restrict_le_self
  obtain ⟨v, hv⟩ := h lam₀ le_rfl u (hg.toLp _) (by
    have hgv : (hg.toLp _ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume]
        fun x => f x - lam₀ * Wkp.value 2 u x := by
      rw [← Measure.ae_restrict_coe_opens_top]
      exact hg.coeFn_toLp
    filter_upwards [heq, hgv] with x hx hx'
    rw [hx, hx'])
  refine ⟨v, hv, ?_⟩
  rw [← Measure.ae_restrict_coe_opens_top] at hv ⊢
  exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv

end PDE

end TauCeti
