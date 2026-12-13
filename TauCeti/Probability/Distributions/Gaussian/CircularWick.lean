/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Bipartite
public import TauCeti.Probability.Distributions.Gaussian.Wick

/-!
# The complex Wick formula for circular Gaussian observables

Let `μ` be a Gaussian measure on a real normed space and let `L a` (`a : α`) and `M b` (`b : β`)
be real-linear complex observables. Suppose that within each family, centred pseudo-covariances
at distinct positions vanish, `E[(L a - E L a) (L a' - E L a')] = 0` and
likewise for `M`, for `a ≠ a'` and `b ≠ b'` respectively. Then the centred mixed moment of the
`L a` and of the conjugates of the `M b` is a permanent:

`E[∏ a, (L a - E L a) * ∏ b, conj (M b - E M b)]`
`  = ∑ e : α ≃ β, ∏ a, E[(L a - E L a) conj (M (e a) - E M (e a))]`.

In particular it vanishes unless `α` and `β` have the same cardinality. This is the complex
Wick/Isserlis formula for circular complex Gaussian vectors (see Reed, 1962), such as
the entries of a matrix from the complex Ginibre ensemble. It follows from the
real-linear Wick formula over the positions `α ⊕ β`: the pairings inside `α` or inside `β`
carry a vanishing pseudo-covariance, so only the matchings given by bijections `α ≃ β`
contribute.

## Main results

* `ProbabilityTheory.IsGaussian.integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv`:
  the permanent formula for a Gaussian measure.
* `ProbabilityTheory.HasGaussianLaw.integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv`:
  the same formula for observables of a random variable with a Gaussian law.
* `ProbabilityTheory.HasGaussianLaw.integral_prod_sub_mul_prod_conj_sub_eq_zero_of_card_ne`:
  the moment vanishes when the numbers of plain and of conjugated factors differ.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §2.4, Lemma 2.4.5 (Gaussian integration by parts).
* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika 12 (1918), 134–139.
* I. S. Reed, *On a moment theorem for complex Gaussian processes*,
  IRE Transactions on Information Theory 8 (1962), 194–195, doi:10.1109/TIT.1962.1057719.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset ComplexConjugate

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Complex Wick formula.** For a Gaussian measure `μ` and real-linear complex observables
`L a` and `M b` whose centred pseudo-covariances `E[(L a - E L a) (L a' - E L a')]` and
`E[(M b - E M b) (M b' - E M b')]` vanish at distinct positions, the centred moment of the
`L a` and of the conjugates of the `M b` is the permanent
`∑ e : α ≃ β, ∏ a, E[(L a - E L a) conj (M (e a) - E M (e a))]`, which is `0` when `α` and
`β` have different cardinalities. -/
theorem integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv (μ : Measure E) [IsGaussian μ]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : α → E →L[ℝ] ℂ) (M : β → E →L[ℝ] ℂ)
    (hL : ∀ a a', a ≠ a' → ∫ x, (L a x - μ[L a]) * (L a' x - μ[L a']) ∂μ = 0)
    (hM : ∀ b b', b ≠ b' → ∫ x, (M b x - μ[M b]) * (M b' x - μ[M b']) ∂μ = 0) :
    ∫ x, (∏ a, (L a x - μ[L a])) * ∏ b, conj (M b x - μ[M b]) ∂μ =
      ∑ e : α ≃ β, ∏ a, ∫ x, (L a x - μ[L a]) * conj (M (e a) x - μ[M (e a)]) ∂μ := by
  -- The conjugated observables are again real-linear.
  let N : α ⊕ β → E →L[ℝ] ℂ :=
    Sum.elim L fun b ↦ Complex.conjCLE.toContinuousLinearMap.comp (M b)
  have hN (b : β) (x : E) : N (.inr b) x - μ[N (.inr b)] = conj (M b x - μ[M b]) := by
    simp only [N, Sum.elim_inr, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, Complex.conjCLE_apply, integral_conj, map_sub]
  have h := integral_prod_sub_clm_eq_sum_perfectMatching μ N
  rw [TauCeti.PerfectMatching.sum_prod_edgeFinset_eq_sum_equiv] at h
  · simpa only [Fintype.prod_sum_type, N, Sum.elim_inl, hN, Sym2.lift_mk] using h
  · intro a a' haa
    simpa only [Sym2.lift_mk, N, Sum.elim_inl] using hL a a' haa
  · intro b b' hbb
    simp only [Sym2.lift_mk, hN, ← map_mul, integral_conj, hM b b' hbb, map_zero]

end ProbabilityTheory.IsGaussian

namespace ProbabilityTheory.HasGaussianLaw

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E}

/-- **Complex Wick formula for a Gaussian random variable.** If `X` has a Gaussian law and the
real-linear complex observables `L a (X ω)`, and also the `M b (X ω)`, have vanishing centred
pseudo-covariances at distinct positions, then the centred moment of the `L a (X ω)` and of the
conjugates of the `M b (X ω)` is the permanent of the centred covariances
`E[(L a (X) - E L a (X)) conj (M b (X) - E M b (X))]`, summed over the bijections `α ≃ β`. -/
theorem integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv (hX : HasGaussianLaw X P)
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : α → E →L[ℝ] ℂ) (M : β → E →L[ℝ] ℂ)
    (hL : ∀ a a', a ≠ a' → ∫ ω, (L a (X ω) - ∫ ω', L a (X ω') ∂P) *
      (L a' (X ω) - ∫ ω', L a' (X ω') ∂P) ∂P = 0)
    (hM : ∀ b b', b ≠ b' → ∫ ω, (M b (X ω) - ∫ ω', M b (X ω') ∂P) *
      (M b' (X ω) - ∫ ω', M b' (X ω') ∂P) ∂P = 0) :
    ∫ ω, (∏ a, (L a (X ω) - ∫ ω', L a (X ω') ∂P)) *
        ∏ b, conj (M b (X ω) - ∫ ω', M b (X ω') ∂P) ∂P =
      ∑ e : α ≃ β, ∏ a, ∫ ω, (L a (X ω) - ∫ ω', L a (X ω') ∂P) *
        conj (M (e a) (X ω) - ∫ ω', M (e a) (X ω') ∂P) ∂P := by
  let := hX.isGaussian_map
  have hmean (T : E →L[ℝ] ℂ) : (P.map X)[T] = ∫ ω, T (X ω) ∂P :=
    integral_map hX.aemeasurable T.continuous.aestronglyMeasurable
  have hint {f : E → ℂ} (hf : Continuous f) : ∫ x, f x ∂(P.map X) = ∫ ω, f (X ω) ∂P :=
    integral_map hX.aemeasurable hf.aestronglyMeasurable
  have h := IsGaussian.integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv (P.map X) L M
    (fun a a' haa ↦ by rw [hint (by fun_prop)]; simpa only [hmean] using hL a a' haa)
    (fun b b' hbb ↦ by rw [hint (by fun_prop)]; simpa only [hmean] using hM b b' hbb)
  simp only [hmean] at h
  rw [hint (by fun_prop)] at h
  rw [h]
  exact sum_congr rfl fun e _ ↦ prod_congr rfl fun a _ ↦ hint (by fun_prop)

/-- The centred moment of circular complex Gaussian observables vanishes when the numbers of
plain and of conjugated factors differ. -/
theorem integral_prod_sub_mul_prod_conj_sub_eq_zero_of_card_ne (hX : HasGaussianLaw X P)
    {α β : Type*} [Fintype α] [Fintype β]
    (L : α → E →L[ℝ] ℂ) (M : β → E →L[ℝ] ℂ)
    (hL : ∀ a a', a ≠ a' → ∫ ω, (L a (X ω) - ∫ ω', L a (X ω') ∂P) *
      (L a' (X ω) - ∫ ω', L a' (X ω') ∂P) ∂P = 0)
    (hM : ∀ b b', b ≠ b' → ∫ ω, (M b (X ω) - ∫ ω', M b (X ω') ∂P) *
      (M b' (X ω) - ∫ ω', M b' (X ω') ∂P) ∂P = 0)
    (hcard : Fintype.card α ≠ Fintype.card β) :
    ∫ ω, (∏ a, (L a (X ω) - ∫ ω', L a (X ω') ∂P)) *
        ∏ b, conj (M b (X ω) - ∫ ω', M b (X ω') ∂P) ∂P = 0 := by
  classical
  have : IsEmpty (α ≃ β) := ⟨fun e ↦ hcard (Fintype.card_congr e)⟩
  rw [hX.integral_prod_sub_mul_prod_conj_sub_eq_sum_equiv L M hL hM,
    Finset.univ_eq_empty, sum_empty]

end ProbabilityTheory.HasGaussianLaw
