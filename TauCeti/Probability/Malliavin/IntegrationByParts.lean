/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Chaos.Derivative
public import TauCeti.Probability.Malliavin.Divergence
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.EuclideanComp
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Malliavin.ChainRule
import TauCeti.Probability.Stein.ConditionalPositivity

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

* `TauCeti.IsIsonormal.ouGeneratorDom_le_sobolev12`: the generator domain lies in `𝔻^{1,2}`.
* `TauCeti.IsIsonormal.ouPseudoInverse_mem_sobolev12`: `L⁻¹ G ∈ 𝔻^{1,2}` for every `G ∈ L²(P)`.
* `TauCeti.IsIsonormal.integral_inner_neg_malliavinDeriv_ouPseudoInverse`: the chaos identity
  `E⟪DΦ, −DL⁻¹G⟫ = E[G Φ] − E G · E Φ` for `Φ ∈ 𝔻^{1,2}` and `G ∈ L²(P)`.
* `TauCeti.IsIsonormal.isDivergence_neg_malliavinDeriv_ouPseudoInverse`: a centred `G ∈ L²(P)` is
  a divergence of `−DL⁻¹G`.
* `TauCeti.IsIsonormal.integral_mul_comp_euclidean`: the integration-by-parts formula above, and
  `TauCeti.IsIsonormal.integral_mul_comp`, its case `m = 1`.
* `TauCeti.IsDivergence.integral_mul_comp`: `E[G g(F)] = E[g′(F) ⟪DF, u⟫]` for a divergence
  `G = δ(u)` and `F ∈ 𝔻^{1,2}`, the counterpart of the previous formula for a divergence.
* `TauCeti.IsIsonormal.condExp_inner_nonneg`: `E[⟪DF, −DL⁻¹F⟫ | F] ≥ 0` almost surely.

The integration-by-parts formulas and the conditional nonnegativity need no centring, since `D`
and `L⁻¹` do not see constants. Centring is needed only for `G` to be a divergence of `−DL⁻¹G`,
since every divergence has mean zero. In the integration-by-parts formula, `G` need not be a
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

/-- The domain of the Ornstein–Uhlenbeck generator lies in `𝔻^{1,2}` since the chaos
weights satisfy `n ≤ n²`. -/
theorem ouGeneratorDom_le_sobolev12 (hW : IsIsonormal W P) :
    ouGeneratorDom W P ≤ sobolev12 W P := by
  intro F hF
  obtain ⟨hG, hs⟩ := mem_ouGeneratorDom_iff_summable.1 hF
  refine (hW.mem_sobolev12_iff _).1.2 ⟨hG,
    hs.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Nat.le_self_pow two_ne_zero n

/-- The pseudo-inverse maps every `G ∈ L²(P)` into `𝔻^{1,2}` through the generator domain. -/
theorem ouPseudoInverse_mem_sobolev12 (hW : IsIsonormal W P) (G : Lp ℝ 2 P) :
    ouPseudoInverse W P G ∈ sobolev12 W P :=
  hW.ouGeneratorDom_le_sobolev12 (hW.ouPseudoInverse_mem_ouGeneratorDom G)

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
    have hsa := Submodule.inner_starProjection_right_of_mem (chaosProj_apply_mem W P n Φ) G
    rw [← chaosProj_def, real_inner_comm G] at hsa
    rw [innerSL_apply_apply, hW.chaosProj_ouPseudoInverse, inner_neg_right, inner_smul_right,
      hsa]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [real_inner_comm Φ G, real_inner_comm (chaosProj W P 0 Φ) G, chaosProj_zero, toL2_const,
    L2.inner_const_left, L2.inner_def, L2.inner_def] at heq
  simp only [RCLike.inner_apply, conj_trivial] at heq
  simp only [inner_neg_right, integral_neg, heq]

/-- **A centred functional is a divergence.** For an isonormal process on a complete `H`, every
centred `G ∈ L²(P)` is a divergence of `−DL⁻¹G`: `E[G Φ] = E⟪DΦ, −DL⁻¹G⟫` for every
`Φ ∈ 𝔻^{1,2}`, by the chaos identity. -/
theorem isDivergence_neg_malliavinDeriv_ouPseudoInverse (hW : IsIsonormal W P) {G : Lp ℝ 2 P}
    (hG : ∫ ω, G ω ∂P = 0) :
    IsDivergence W P (-malliavinDeriv W P (ouPseudoInverse W P G)) G := by
  refine isDivergence_iff.2 fun Φ hΦ ↦ ?_
  have h := hW.integral_inner_neg_malliavinDeriv_ouPseudoInverse hΦ G
  rw [hG, zero_mul, sub_zero] at h
  rw [L2.inner_def, L2.inner_def, integral_congr_ae ((Lp.coeFn_neg _).mono fun ω hω ↦
    congrArg (⟪malliavinDeriv W P Φ ω, ·⟫) (hω.trans (Pi.neg_apply _ _))), h]
  simp only [RCLike.inner_apply, conj_trivial]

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
    refine (PiLp.norm_fderiv_comp_proj (𝕜 := ℝ) 0 g x).trans_le ?_
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    exact hC _
  have h := hW.integral_mul_comp_euclidean (F := fun _ ↦ G) (G := F) (fun _ ↦ hG)
    (hg.comp π.contDiff) ⟨C, hdC⟩
  simpa only [Fin.sum_univ_one, (hd _).fderiv, π, Function.comp_apply, PiLp.proj_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, PiLp.single_eq_same,
    one_apply_eq_self, smul_eq_mul, one_mul] using h

/-- **Conditional positivity of the random variance.** For an isonormal process on a complete `H`
and `F ∈ L²(P)`, `E[⟪DF, −DL⁻¹F⟫ | F] ≥ 0` almost surely. For `F ∉ 𝔻^{1,2}` this is trivial,
as then `DF = 0`. -/
theorem condExp_inner_nonneg (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    0 ≤ᵐ[P] P[fun ω ↦ ⟪malliavinDeriv W P F ω,
        -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫ |
      MeasurableSpace.comap (⇑F) inferInstance] := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · apply Probability.condExp_nonneg_of_stein_identity (c := ∫ ω, F ω ∂P)
    intro g hg hg'
    obtain ⟨C, hC⟩ := hg'
    have hm : MemLp (fun ω ↦ g (F ω)) 2 P :=
      LipschitzWith.comp_memLp_of_isFiniteMeasure (lipschitzWith_of_norm_fderiv_le
        (hg.differentiable one_ne_zero) fun x ↦ by
          rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
          exact hC x) (Lp.memLp F)
    have hi : Integrable (fun ω ↦ F ω * g (F ω)) P := (Lp.memLp F).integrable_mul hm
    simp only [sub_mul]
    rw [integral_sub hi ((hm.integrable one_le_two).const_mul _),
      integral_const_mul, hW.integral_mul_comp hF hg ⟨C, hC⟩, add_sub_cancel_left]
  · apply condExp_nonneg
    filter_upwards [Lp.coeFn_zero (E := H) (p := 2) (μ := P)] with ω hω
    simp only [malliavinDeriv_of_notMem hF, hω, Pi.zero_apply, inner_zero_left, le_refl]

end IsIsonormal

/-- **Integration by parts against a divergence.** For an isonormal process on a complete `H`, let
`G` be a divergence of `u` and `F ∈ 𝔻^{1,2}`. Then for every `C¹` function `g` with bounded
derivative, `E[G g(F)] = E[g′(F) ⟪DF, u⟫]`. -/
theorem IsDivergence.integral_mul_comp (hW : IsIsonormal W P) {u : Lp H 2 P} {G : Lp ℝ 2 P}
    (hu : IsDivergence W P u G) {F : Lp ℝ 2 P} (hF : F ∈ sobolev12 W P) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg' : ∃ C, ∀ x, |deriv g x| ≤ C) :
    ∫ ω, G ω * g (F ω) ∂P = ∫ ω, deriv g (F ω) * ⟪malliavinDeriv W P F ω, u ω⟫ ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hg'
  -- `g(F)` and `g′(F) DF` are square integrable, and form a pair of the graph of `D`.
  have hm : MemLp (fun ω ↦ g (F ω)) 2 P :=
    LipschitzWith.comp_memLp_of_isFiniteMeasure (lipschitzWith_of_norm_fderiv_le
      (hg.differentiable one_ne_zero) fun x ↦ by
        rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
        exact hC x) (Lp.memLp F)
  have hd : MemLp (fun ω ↦ deriv g (F ω) • malliavinDeriv W P F ω) 2 P :=
    (memLp_top_of_bound ((hg.continuous_deriv le_rfl).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable F)) C (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
        (hC _))).smul (Lp.memLp (malliavinDeriv W P F))
  obtain ⟨hΦ, hDΦ⟩ := hW.mem_malliavinGraph_iff.1 (mk_mem_malliavinGraph_comp_real
    (mk_malliavinDeriv_mem_malliavinGraph hF) hg hC hm.coeFn_toLp hd.coeFn_toLp)
  -- The divergence relation tested against `g(F)`.
  have h := isDivergence_iff.1 hu _ hΦ
  rw [hDΦ, L2.inner_def, L2.inner_def] at h
  refine (integral_congr_ae (hm.coeFn_toLp.mono fun ω hω ↦ ?_)).trans (h.trans
    (integral_congr_ae (hd.coeFn_toLp.mono fun ω hω ↦ ?_)))
  · simp [hω]
  · simp only [hω, real_inner_smul_left]

end TauCeti
