/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Derivative
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.MeasureTheory.Function.ConditionalExpectation.ContinuousTest
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.EuclideanComp
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Malliavin.ChainRule

/-!
# Malliavin integration by parts and the random variance

Let `W` be an isonormal Gaussian process on a complete real inner product space `H`, with
Malliavin derivative `D` and the pseudo-inverse `L⁻¹` of the Ornstein–Uhlenbeck generator. This
file proves the integration-by-parts formula that turns the Malliavin calculus into Stein bounds:
for `F₁, …, Fₘ ∈ 𝔻^{1,2}`, a square-integrable `G` and `φ : ℝᵐ → ℝ` of class `C¹` with bounded
derivative,

`E[G φ(F)] = E G · E φ(F) + ∑ᵢ E[∂ᵢφ(F) ⟪DFᵢ, −DL⁻¹G⟫]`,

and the conditional nonnegativity `E[⟪DF, −DL⁻¹F⟫ | F] ≥ 0` of the random variance of `F`.

## Main results

* `TauCeti.IsIsonormal.ouPseudoInverse_mem_sobolev12`: `L⁻¹ G ∈ 𝔻^{1,2}` for every `G ∈ L²(P)`.
* `TauCeti.IsIsonormal.integral_inner_neg_malliavinDeriv_ouPseudoInverse`: the chaos identity
  `E⟪DΦ, −DL⁻¹G⟫ = E[G Φ] − E G · E Φ` for `Φ ∈ 𝔻^{1,2}` and `G ∈ L²(P)`.
* `TauCeti.IsIsonormal.integral_mul_comp_euclidean`: the integration-by-parts formula above, and
  `TauCeti.IsIsonormal.integral_mul_comp`, its case `m = 1`.
* `TauCeti.IsIsonormal.integral_comp_mul_inner_nonneg`: `E[g(F) ⟪DF, −DL⁻¹F⟫] ≥ 0` for every
  nonnegative bounded continuous `g`.
* `TauCeti.IsIsonormal.condExp_inner_nonneg`: `E[⟪DF, −DL⁻¹F⟫ | F] ≥ 0` almost surely.

No centring is needed anywhere, since `D` and `L⁻¹` do not see constants, and `G` need not be a
functional of `W`: only its projection onto the functionals of `W` enters both sides. For
`F ∉ 𝔻^{1,2}` the conditional nonnegativity is trivial, as `DF = 0` by convention.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 2.9.1, p. 53, and Proposition 2.9.4, p. 54.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-- For an isonormal process on a complete `H`, `L⁻¹ G ∈ 𝔻^{1,2}` for every `G ∈ L²(P)`: its
chaos components are `-n⁻¹ Jₙ G`, so `∑ₙ n ‖Jₙ L⁻¹ G‖² ≤ ‖G‖²`. -/
theorem ouPseudoInverse_mem_sobolev12 (hW : IsIsonormal W P) (G : Lp ℝ 2 P) :
    ouPseudoInverse W P G ∈ sobolev12 W P := by
  refine (hW.mem_sobolev12_iff _).1.2 ⟨hW.ouPseudoInverse_mem_gaussianL2 G,
    (hW.summable_norm_sq_chaosProj G).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_⟩
  rw [hW.chaosProj_ouPseudoInverse, norm_neg, norm_smul, mul_pow, ← mul_assoc,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (by positivity) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [sq, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]
    exact Nat.cast_inv_le_one n

/-- **The chaos identity.** For an isonormal process on a complete `H`, `Φ ∈ 𝔻^{1,2}` and every
`G ∈ L²(P)`, `E⟪DΦ, −DL⁻¹G⟫ = E[G Φ] − E G · E Φ`. -/
theorem integral_inner_neg_malliavinDeriv_ouPseudoInverse (hW : IsIsonormal W P)
    {Φ : Lp ℝ 2 P} (hΦ : Φ ∈ sobolev12 W P) (G : Lp ℝ 2 P) :
    ∫ ω, ⟪malliavinDeriv W P Φ ω, -malliavinDeriv W P (ouPseudoInverse W P G) ω⟫ ∂P =
      ∫ ω, G ω * Φ ω ∂P - (∫ ω, G ω ∂P) * ∫ ω, Φ ω ∂P := by
  have := hW.isProbabilityMeasure
  -- `∑ₙ ⟪G, Jₙ Φ⟫ = ⟪G, Φ⟫`, and the term of order `0` is `E G · E Φ`.
  have hsum := (((hW.hasSum_chaosProj (hW.sobolev12_le_gaussianL2 hΦ)).mapL
    (innerSL ℝ G)).sub (hasSum_ite_eq 0 ⟪G, chaosProj W P 0 Φ⟫))
  have hD := (hW.hasSum_inner_malliavinDeriv hΦ (hW.ouPseudoInverse_mem_sobolev12 G)).neg
  have heq : ⟪G, Φ⟫ - ⟪G, chaosProj W P 0 Φ⟫ =
      -⟪malliavinDeriv W P Φ, malliavinDeriv W P (ouPseudoInverse W P G)⟫ := by
    refine hsum.unique (hD.congr_fun fun n ↦ ?_)
    -- `Jₙ` is a self-adjoint idempotent: `⟪Jₙ Φ, Jₙ G⟫ = ⟪G, Jₙ Φ⟫`.
    have hsa := Submodule.inner_starProjection_left_eq_right (wienerChaos W P n)
      (chaosProj W P n Φ) G
    rw [← chaosProj_def, chaosProj_eq_self_iff.2 (chaosProj_apply_mem W P n Φ),
      real_inner_comm] at hsa
    rw [innerSL_apply_apply, hW.chaosProj_ouPseudoInverse, inner_neg_right, inner_smul_right,
      ← hsa]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [real_inner_comm Φ G, real_inner_comm (chaosProj W P 0 Φ) G, chaosProj_zero, toL2_const,
    L2.inner_const_left, L2.inner_def, L2.inner_def] at heq
  simp only [RCLike.inner_apply, conj_trivial] at heq
  simp only [inner_neg_right, integral_neg, heq]

/-- **Malliavin integration by parts.** For an isonormal process on a complete `H`,
`F₁, …, Fₘ ∈ 𝔻^{1,2}`, every `G ∈ L²(P)` and `φ : ℝᵐ → ℝ` of class `C¹` with bounded derivative,
`E[G φ(F)] = E G · E φ(F) + ∑ᵢ E[∂ᵢφ(F) ⟪DFᵢ, −DL⁻¹G⟫]`. -/
theorem integral_mul_comp_euclidean (hW : IsIsonormal W P) {m : ℕ} {F : Fin m → Lp ℝ 2 P}
    (hF : ∀ i, F i ∈ sobolev12 W P) {G : Lp ℝ 2 P} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ' : ∃ C, ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    ∫ ω, G ω * φ (WithLp.toLp 2 fun i ↦ F i ω) ∂P =
      (∫ ω, G ω ∂P) * (∫ ω, φ (WithLp.toLp 2 fun i ↦ F i ω) ∂P) +
        ∑ i, ∫ ω, fderiv ℝ φ (WithLp.toLp 2 fun i ↦ F i ω) (EuclideanSpace.single i 1) *
          ⟪malliavinDeriv W P (F i) ω,
            -malliavinDeriv W P (ouPseudoInverse W P G) ω⟫ ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hφ'
  have hm : MemLp (fun ω ↦ φ (WithLp.toLp 2 fun i ↦ F i ω)) 2 P :=
    memLp_comp_toLp_of_norm_fderiv_le (fun i ↦ Lp.memLp (F i)) (hφ.differentiable one_ne_zero) hC
  have hΦ := mem_sobolev12_comp hF hφ hC hm.coeFn_toLp
  have h := hW.integral_inner_neg_malliavinDeriv_ouPseudoInverse hΦ G
  -- Replace `Φ` by `φ(F)` and `DΦ` by `∑ᵢ ∂ᵢφ(F) DFᵢ`, by the chain rule.
  rw [integral_congr_ae hm.coeFn_toLp,
    integral_congr_ae (hm.coeFn_toLp.mono fun ω hω ↦ congrArg (G ω * ·) hω),
    integral_congr_ae ((hW.malliavinDeriv_comp hF hφ hC hm.coeFn_toLp).mono fun ω hω ↦ by
      rw [hω, sum_inner]), integral_finsetSum _ fun i _ ↦ ?_] at h
  · simp only [real_inner_smul_left] at h
    linarith
  -- Each term is a bounded function times an integrable one.
  have hv : AEMeasurable (fun ω ↦ (WithLp.toLp 2 fun i ↦ F i ω : EuclideanSpace ℝ (Fin m))) P :=
    (AEStronglyMeasurable.of_eval_piLp fun i ↦ Lp.aestronglyMeasurable (F i)).aemeasurable
  refine (Integrable.bdd_mul (c := C) ?_
    ((measurable_fderiv_apply_const ℝ φ _).comp_aemeasurable hv).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)).congr (.of_forall fun ω ↦ (real_inner_smul_left _ _ _).symm)
  · simpa only [inner_neg_right, Pi.neg_def] using (L2.integrable_inner (𝕜 := ℝ) _ _).neg
  · exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hC _)

/-- **One-dimensional Malliavin integration by parts.** For an isonormal process on a complete
`H`, every `F ∈ L²(P)`, `G ∈ 𝔻^{1,2}` and `g : ℝ → ℝ` of class `C¹` with bounded derivative,
`E[F g(G)] = E F · E g(G) + E[g'(G) ⟪DG, −DL⁻¹F⟫]`. -/
theorem integral_mul_comp (hW : IsIsonormal W P) {F G : Lp ℝ 2 P} (hG : G ∈ sobolev12 W P)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg' : ∃ C, ∀ x, |deriv g x| ≤ C) :
    ∫ ω, F ω * g (G ω) ∂P = (∫ ω, F ω ∂P) * (∫ ω, g (G ω) ∂P) +
      ∫ ω, deriv g (G ω) *
        ⟪malliavinDeriv W P G ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫ ∂P := by
  obtain ⟨C, hC⟩ := hg'
  -- Apply the multivariate formula to `g ∘ π`, with `π` the coordinate of `ℝ¹`.
  set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (g ∘ π) ((ContinuousLinearMap.smulRight 1 (deriv g (π x))).comp π) x :=
    (hg.differentiable one_ne_zero _).hasDerivAt.hasFDerivAt.comp x π.hasFDerivAt
  have hdC (x : EuclideanSpace ℝ (Fin 1)) : ‖fderiv ℝ (g ∘ π) x‖ ≤ C := by
    rw [(hd x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hC 0)) fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, norm_smul,
      mul_comm C]
    exact mul_le_mul (PiLp.norm_apply_le y 0) (hC _) (norm_nonneg _) (norm_nonneg _)
  have h := hW.integral_mul_comp_euclidean (F := fun _ ↦ G) (G := F) (fun _ ↦ hG)
    (hg.comp π.contDiff) ⟨C, hdC⟩
  simpa only [Fin.sum_univ_one, (hd _).fderiv, π, Function.comp_apply, PiLp.proj_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, PiLp.single_eq_same,
    one_apply_eq_self, smul_eq_mul, one_mul] using h

/-- For an isonormal process on a complete `H`, `F ∈ L²(P)` and a nonnegative bounded
continuous `g : ℝ → ℝ`, `E[g(F) ⟪DF, −DL⁻¹F⟫] ≥ 0`. For `F ∉ 𝔻^{1,2}` the integral is `0`, as
then `DF = 0`. -/
theorem integral_comp_mul_inner_nonneg (hW : IsIsonormal W P) (F : Lp ℝ 2 P)
    {g : BoundedContinuousFunction ℝ ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ ω, g (F ω) *
      ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫ ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  swap
  · refine integral_nonneg_of_ae ?_
    filter_upwards [Lp.coeFn_zero (E := H) (p := 2) (μ := P)] with ω hω
    simp only [malliavinDeriv_of_notMem hF, hω, Pi.zero_apply, inner_zero_left, mul_zero, le_refl]
  -- Integrate by parts against `Γ(F)`, with `Γ` the primitive of `g` vanishing at `c = E F`.
  set c := ∫ ω, F ω ∂P with hc
  set Γ : ℝ → ℝ := fun x ↦ ∫ t in c..x, g t
  have hΓ (x : ℝ) : HasDerivAt Γ (g x) x := (g.continuous.integral_hasStrictDerivAt c x).hasDerivAt
  have hΓd : deriv Γ = g := funext fun x ↦ (hΓ x).deriv
  have hΓ1 : ContDiff ℝ 1 Γ := contDiff_one_iff_deriv.2
    ⟨fun x ↦ (hΓ x).differentiableAt, hΓd ▸ g.continuous⟩
  have h := hW.integral_mul_comp (F := F) hF hΓ1
    ⟨‖g‖, fun x ↦ hΓd ▸ (Real.norm_eq_abs (g x)).symm.trans_le (g.norm_coe_le_norm x)⟩
  rw [hΓd, ← hc] at h
  have hΓm : MemLp (fun ω ↦ Γ (F ω)) 2 P :=
    LipschitzWith.comp_memLp_of_isFiniteMeasure (lipschitzWith_of_norm_fderiv_le
      (hΓ1.differentiable one_ne_zero) fun x ↦ by
        rw [← norm_deriv_eq_norm_fderiv, hΓd]
        exact g.norm_coe_le_norm x) (Lp.memLp F)
  have h1 : Integrable (fun ω ↦ F ω * Γ (F ω)) P := (Lp.memLp F).integrable_mul hΓm
  -- So `E[g(F) ⟪DF, −DL⁻¹F⟫] = E[(F − c) Γ(F)]`, and `(x − c) Γ(x) ≥ 0` for every `x`.
  have hint : ∫ ω, (F ω - c) * Γ (F ω) ∂P = ∫ ω, F ω * Γ (F ω) ∂P - c * ∫ ω, Γ (F ω) ∂P := by
    simp only [sub_mul]
    rw [integral_sub h1 ((hΓm.integrable one_le_two).const_mul c), integral_const_mul]
  have key : ∫ ω, g (F ω) * ⟪malliavinDeriv W P F ω,
      -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫ ∂P = ∫ ω, (F ω - c) * Γ (F ω) ∂P := by
    linarith
  rw [key]
  refine integral_nonneg fun ω ↦ ?_
  simp only [Γ]
  rcases le_total c (F ω) with hcF | hcF
  · exact mul_nonneg (sub_nonneg.2 hcF) (intervalIntegral.integral_nonneg_of_forall hcF hg)
  · rw [intervalIntegral.integral_symm, mul_neg, ← neg_mul]
    exact mul_nonneg (neg_nonneg.2 (sub_nonpos.2 hcF))
      (intervalIntegral.integral_nonneg_of_forall hcF hg)

/-- **Conditional positivity of the random variance.** For an isonormal process on a complete `H`
and `F ∈ L²(P)`, `E[⟪DF, −DL⁻¹F⟫ | F] ≥ 0` almost surely. For `F ∉ 𝔻^{1,2}` this is trivial,
as then `DF = 0`. -/
theorem condExp_inner_nonneg (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    0 ≤ᵐ[P] P[fun ω ↦ ⟪malliavinDeriv W P F ω,
        -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫ |
      MeasurableSpace.comap (⇑F) inferInstance] := by
  have := hW.isProbabilityMeasure
  have hT : Integrable (fun ω ↦ ⟪malliavinDeriv W P F ω,
      -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫) P := by
    simpa only [inner_neg_right, Pi.neg_def] using (L2.integrable_inner (𝕜 := ℝ) _ _).neg
  exact (hT.condExp_comap_nonneg_iff (Lp.stronglyMeasurable F).measurable).2 fun g hg ↦
    hW.integral_comp_mul_inner_nonneg F hg

end IsIsonormal

end TauCeti
