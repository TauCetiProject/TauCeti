/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# Higher-order Sobolev embeddings on bounded Lipschitz domains

Let `Ω` be a bounded Lipschitz domain in a finite-dimensional real inner product space `F` of
dimension `n`, such as `EuclideanSpace ℝ (Fin n)`, let `μ` be an additive Haar measure on `F`,
let `1 ≤ p` and let `p⋆` be the Sobolev conjugate, `1/p⋆ = 1/p - 1/n`, with `p⋆ < ∞`, that is
`p < n`. Every derivative of order at most `k` of a function in `W^{k+1,p}(Ω)` lies in
`W^{1,p}(Ω)`, so by the first-order embedding
`TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain` it lies in `L^{p⋆}(Ω)`. Keeping all
the weak derivatives, the inclusion is therefore a continuous linear map
`W^{k+1,p}(Ω) → W^{k,p⋆}(Ω)`. Iterating, `W^{k,p}(Ω) → L^q(Ω)` for `1/q = 1/p - k/n > 0`.
With the subcritical first-order estimate for smaller steps, the iteration more generally gives
`W^{k+1,p}(Ω) → W^{1,q}(Ω)` whenever `1/p - k/n ≤ 1/q ≤ 1/p` and `q < ∞`, also when `k p ≥ n`.

The passage from the first-order embedding to higher order holds on any open set and is
`TauCeti.Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq`; this file feeds it the first-order
embeddings on bounded Lipschitz domains and iterates the exponent bookkeeping. A domain of the
model space `WithLp 2 (ℝ × E)` with a uniform Lipschitz constant is a Lipschitz domain
(`Set.IsLipschitzDomainWith.isLipschitzDomain`), so the statements apply to it as well.

## Main declarations

* `TauCeti.Wkp.exists_sobolevEmbeddingL_of_isLipschitzDomain`: the embedding
  `W^{k+1,p}(Ω) →L[ℝ] W^{k,p⋆}(Ω)`, which preserves the value.
* `TauCeti.Wkp.exists_sobolevEmbeddingL_succ_of_isLipschitzDomain`: at positive target
  order, the embedding `W^{k+2,p}(Ω) →L[ℝ] W^{k+1,p⋆}(Ω)` also preserves the highest weak
  derivative.
* `TauCeti.Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain`: the embedding
  `W^{k+1,p}(Ω) →L[ℝ] W^{1,q}(Ω)` for `1/p - k/n ≤ 1/q ≤ 1/p`, `q < ∞`.
* `TauCeti.Wkp.exists_w1pEmbeddingL_succ_mul_of_isLipschitzDomain`: the embedding
  `W^{k+1,p}(Ω) →L[ℝ] W^{1,(k+1)p}(Ω)` for `n ≤ (k + 1) p`, `1 ≤ p ≤ ∞`.
* `TauCeti.Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain`: for
  `1/p - k/n ≤ 1/q`, `q < ∞`, the value and the weak gradient of `u ∈ W^{k+1,p}(Ω)` lie in
  `L^q(Ω)`.
* `TauCeti.Wkp.memLp_value_and_memLp_gradient_firstOrder_succ_mul_of_isLipschitzDomain`: for
  `n ≤ (k + 1) p`, `1 ≤ p ≤ ∞`, the value and the weak gradient of `u ∈ W^{k+1,p}(Ω)` lie in
  `L^{(k+1)p}(Ω)`, for instance those of `u ∈ W^{2,p}(Ω)` in `L^{2p}(Ω)` for `n ≤ 2 p`.
* `TauCeti.Wkp.exists_lpEmbeddingL_of_isLipschitzDomain`: the embedding
  `W^{k,p}(Ω) →L[ℝ] L^q(Ω)` for `1/q + k/n = 1/p`, `q < ∞`.
* `TauCeti.Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain`: the estimate
  `‖u‖_{L^r(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for `r ≤ q`.
* `TauCeti.Wkp.memLp_value_of_isLipschitzDomain`: every `u ∈ W^{k,p}(Ω)` lies in `L^r(Ω)`
  for `r ≤ q`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.3, Theorem 6 (i).
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12, Part I, Case B.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Higher-order Sobolev embedding on bounded Lipschitz domains.** If `Ω` is a bounded
Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`, `1 ≤ p` and
`1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`, then for every `k` inclusion is a continuous linear map
`W^{k+2,p}(Ω) → W^{k+1,p⋆}(Ω)`. It preserves the value
and the highest weak derivative of the target, the order-`k + 1` derivative; by uniqueness of weak
derivatives it therefore preserves every weak derivative of order at most `k + 1`. -/
theorem Wkp.exists_sobolevEmbeddingL_succ_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (k : ℕ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp mu Ω p (k + 2) →L[ℝ] Wkp mu Ω pstar (k + 1),
      ∀ u, Wkp.value (k + 1) (T u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.value (k + 2) u ∧
        Wkp.iteratedGradient k (T u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (mu := mu) hpstar hexp hΩ hb
  exact Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq le_rfl S hS k

/-- **Higher-order Sobolev embedding on bounded Lipschitz domains.** If `Ω` is a bounded
Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`, `1 ≤ p` and
`1/p⋆ + 1/n = 1/p` with `p⋆ < ∞`, then for every `k` inclusion is a continuous linear map
`W^{k+1,p}(Ω) → W^{k,p⋆}(Ω)`, preserving the value.
At positive target order the highest derivative is preserved as well
(`TauCeti.Wkp.exists_sobolevEmbeddingL_succ_of_isLipschitzDomain`). -/
theorem Wkp.exists_sobolevEmbeddingL_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (k : ℕ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] Wkp mu Ω pstar k,
      ∀ u, Wkp.value k (T u) =ᵐ[mu.restrict (Ω : Set F)]
        Wkp.value (k + 1) u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (mu := mu) hpstar hexp hΩ hb
  exact Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S hS k

/-- Iteration of the first-order embedding with steps `t ≤ 1/n` down to `W^{1,q}(Ω)`, where
`1/q + k t = 1/p`. Each step `W^{1,p}(Ω) → L^r(Ω)` with `1/r + t = 1/p` is the subcritical
estimate when `t < 1/n` and the Sobolev embedding when `t = 1/n`. -/
private theorem exists_lipschitzWkpW1pEmbedding [Nontrivial F]
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {t : ℝ≥0∞}
    (ht : t ≤ (finrank ℝ F : ℝ≥0∞)⁻¹) :
    ∀ (k : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≠ ∞ → q⁻¹ + k * t = p⁻¹ →
      ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω q,
        ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.value (k + 1) u
  | 0, p, q, _, _, _, hexp => by
    obtain rfl : q = p := by simpa using hexp
    exact ⟨Wkp.firstOrderL 0, fun u ↦ by rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]⟩
  | k + 1, p, q, _, _, hq, hexp => by
    obtain ⟨r, hr, hrinv⟩ := exists_inv_eq_inv_add_of_ne_top hq (k * t)
    have hrexp : r⁻¹ + t = p⁻¹ := by
      rw [hrinv, ← hexp]
      push_cast
      ring
    have : Fact (1 ≤ r) := ⟨one_le_of_inv_add_eq_inv hrexp⟩
    have hle : p⁻¹ ≤ r⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ := by
      rw [← hrexp]
      gcongr
    obtain ⟨S, hS⟩ : ∃ S : Wkp mu Ω p (k + 2) →L[ℝ] Wkp mu Ω r (k + 1),
        ∀ u, Wkp.value (k + 1) (S u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.value (k + 2) u := by
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨S₁, hS₁⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
          (W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain (mu := mu) hr hlt hΩ
            hb)
        exact Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S₁ hS₁ (k + 1)
      · exact Wkp.exists_sobolevEmbeddingL_of_isLipschitzDomain hr heq.symm hΩ hb (k + 1)
    obtain ⟨T, hT⟩ := exists_lipschitzWkpW1pEmbedding hΩ hb ht k (p := r) (q := q) hq
      hrinv.symm
    exact ⟨T.comp S, fun u ↦ (hT (S u)).trans (hS u)⟩

/-- **Higher-order Sobolev embedding into `W^{1,q}` on bounded Lipschitz domains.** If `Ω` is a
bounded Lipschitz domain in a nontrivial `F` of dimension `n` with an additive Haar measure `μ`,
`1 ≤ p` and
`1/p - k/n ≤ 1/q ≤ 1/p` with `q < ∞`, then inclusion is a continuous linear map
`W^{k+1,p}(Ω) → W^{1,q}(Ω)`, preserving the value. At `1/q = 1/p - k/n` this is the iterated exact
Sobolev embedding; the other exponents also reach targets with `k p ≥ n`. -/
theorem Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain [Nontrivial F] (k : ℕ) {q : ℝ≥0∞}
    [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hq₁ : p⁻¹ ≤ q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hq₂ : q⁻¹ ≤ p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω q,
      ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)]
        Wkp.value (k + 1) u := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine exists_lipschitzWkpW1pEmbedding hΩ hb zero_le 0 hq ?_
    simpa using hq₂.antisymm (by simpa using hq₁)
  -- The ladder with equal steps `t = (1/p - 1/q)/k ≤ 1/n`.
  refine exists_lipschitzWkpW1pEmbedding hΩ hb (t := (p⁻¹ - q⁻¹) / k) ?_ k hq ?_
  · refine ENNReal.div_le_of_le_mul ?_
    rwa [tsub_le_iff_left, mul_comm]
  · rw [ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hk) (ENNReal.natCast_ne_top k),
      add_tsub_cancel_of_le hq₂]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
/-- In dimension zero every function is constant, so for a finite measure its `L^q` norm is at most
a constant multiple of its `L^p` norm, for all `q` and all `p ≠ 0`. -/
private theorem exists_eLpNorm_le_of_subsingleton [Subsingleton F] {ν : Measure F}
    [IsFiniteMeasure ν] {p : ℝ≥0∞} (hp : p ≠ 0) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ f : F → ℝ, eLpNorm f q ν ≤ C * eLpNorm f p ν := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun f ↦ by simp⟩
  rcases eq_or_ne ν 0 with rfl | hν
  · exact ⟨0, fun f ↦ by simp⟩
  have h0 : ν univ ≠ 0 := Measure.measure_univ_ne_zero.2 hν
  have htop (r : ℝ) : ν univ ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero h0 (measure_ne_top ν _)
  have hne (r : ℝ) : ν univ ^ r ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0]
  refine ⟨(ν univ ^ (1 / q.toReal) / ν univ ^ (1 / p.toReal)).toNNReal, fun f ↦ le_of_eq ?_⟩
  rw [show f = fun _ ↦ f 0 from funext fun x ↦ congrArg f (Subsingleton.elim x 0),
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (htop _) (hne _)), eLpNorm_const _ hq hν,
    eLpNorm_const _ hp hν, mul_left_comm, ENNReal.div_mul_cancel (hne _) (htop _)]

/-- In dimension zero, inclusion is a continuous linear map `W^{k+2,p}(Ω) → W^{1,q}(Ω)` preserving
the value, for every exponent `q ≥ 1`. -/
private theorem exists_w1pEmbeddingL_of_subsingleton [Subsingleton F] (k : ℕ) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] :
    ∃ T : Wkp mu Ω p (k + 2) →L[ℝ] W1p mu Ω q,
      ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)] Wkp.value (k + 2) u := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_subsingleton (ν := mu.restrict (Ω : Set F))
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' q
  obtain ⟨S, hS⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le (mu := mu) (p := p) (r := q)
    (subset_rfl : (Ω : Set F) ⊆ Ω) ⟨C, fun u ↦ (hC _).trans (by
      gcongr
      rw [← Lp.eNorm_def]
      exact eNorm_le_iff_norm_le.2 (W1p.norm_value_le u))⟩
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S hS (k + 1)
  refine ⟨(Wkp.firstOrderL k).comp T, fun u ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, Wkp.firstOrderL_apply, Wkp.value_firstOrder]
  exact hT u

/-- **The embedding `W^{k+1,p}(Ω) → W^{1,(k+1)p}(Ω)` on bounded Lipschitz domains.** If `Ω` is a
bounded Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`, `1 ≤ p ≤ ∞`
and `n ≤ (k + 1) p`, then inclusion is a continuous linear map
`W^{k+1,p}(Ω) → W^{1,(k+1)p}(Ω)`, preserving the value. The instance `1 ≤ (k + 1) p` of the target
space is part of the statement and is derived from `1 ≤ p`. For `n > 0` and `p < ∞` this is the case
`q = (k + 1) p` of `TauCeti.Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain`; for `p = ∞` it
forgets the derivatives of order greater than one; and for `n = 0` every function is constant and
all the `L^q` norms are equivalent. -/
theorem Wkp.exists_w1pEmbeddingL_succ_mul_of_isLipschitzDomain (k : ℕ)
    (hkp : (finrank ℝ F : ℝ≥0∞) ≤ (k + 1) * p)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    letI : Fact (1 ≤ ((k : ℝ≥0∞) + 1) * p) := ⟨one_le_mul le_add_self Fact.out⟩
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω ((k + 1) * p),
      ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)]
        Wkp.value (k + 1) u := by
  suffices h : ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q = (k + 1) * p →
      ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω q,
        ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)] Wkp.value (k + 1) u by
    let _ : Fact (1 ≤ ((k : ℝ≥0∞) + 1) * p) := ⟨one_le_mul le_add_self Fact.out⟩
    exact h _ rfl
  intro q _ hq
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl : q = ∞ := by rw [hq, ENNReal.mul_top (by simp)]
    exact ⟨Wkp.firstOrderL k, fun u ↦ by rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]⟩
  rcases subsingleton_or_nontrivial F with hF | hF
  · rcases k with _ | k
    · obtain rfl : q = p := by simpa using hq
      exact ⟨Wkp.firstOrderL 0, fun u ↦ by rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]⟩
    · exact exists_w1pEmbeddingL_of_subsingleton k
  rw [← Nat.cast_add_one] at hkp hq
  subst hq
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv hkp
  exact Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain k
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hp) hq₁ hq₂ hΩ hb

/-- **The value and the weak gradient in `L^q` on bounded Lipschitz domains.** If `Ω` is a
bounded Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`,
`1 ≤ p` and `1/p - k/n ≤ 1/q` with `q < ∞`,
then the value and the weak gradient of every `u ∈ W^{k+1,p}(Ω)` lie in `L^q(Ω)`. For `q ≤ p` the
exponent condition holds automatically, and the conclusion only uses that `Ω` has finite measure. -/
theorem Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain (k : ℕ)
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hq₁ : p⁻¹ ≤ q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : Wkp mu Ω p (k + 1)) :
    MemLp (Wkp.value (k + 1) u) q (mu.restrict (Ω : Set F)) ∧
      MemLp (W1p.gradient (Wkp.firstOrder k u)) q
        (mu.restrict (Ω : Set F)) := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rcases le_total q p with hqp | hpq
  · exact ⟨(Lp.memLp _).mono_exponent hqp, (Lp.memLp _).mono_exponent hqp⟩
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- In dimension zero the space is finite.
    exact ⟨.of_discrete, .of_discrete⟩
  let _ : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ p).trans hpq⟩
  obtain ⟨T, hT⟩ := Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) k hq hq₁
    (ENNReal.inv_le_inv.2 hpq) hΩ hb
  -- Weak gradients are determined by the values, across exponents.
  have hg (z₁ : Wkp mu Ω q 1) (z₂ : Wkp mu Ω p 1)
      (h : W1p.value z₁ =ᵐ[mu.restrict (Ω : Set F)] W1p.value z₂) :
      W1p.gradient z₁ =ᵐ[mu.restrict (Ω : Set F)] W1p.gradient z₂ := by
    rw [← Wkp.iteratedGradient_zero, ← Wkp.iteratedGradient_zero]
    exact Wkp.iteratedGradient_ae_eq_of_value_ae_eq 0 (by rwa [Wkp.value_one, Wkp.value_one])
  exact ⟨(Lp.memLp (W1p.value (T u))).ae_eq (hT u), (Lp.memLp (W1p.gradient (T u))).ae_eq
    (hg (T u) (Wkp.firstOrder k u) (by rw [Wkp.value_firstOrder]; exact hT u))⟩

/-- **The value and the weak gradient in `L^{(k+1)p}` on bounded Lipschitz domains.** If `Ω` is
a bounded Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`,
`1 ≤ p ≤ ∞` and `n ≤ (k + 1) p`, then
the value and the weak gradient of every `u ∈ W^{k+1,p}(Ω)` lie in `L^{(k+1)p}(Ω)`. For `p < ∞` this
is the case `q = (k + 1) p` of
`TauCeti.Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain`; for `p = ∞` both
functions are in `L^∞(Ω)` already. For `k = 1` and `n ≤ 2 p` it says that the value and the weak
gradient of every `u ∈ W^{2,p}(Ω)` lie in `L^{2p}(Ω)`. The continuous linear map into
`W^{1,(k+1)p}(Ω)` is `TauCeti.Wkp.exists_w1pEmbeddingL_succ_mul_of_isLipschitzDomain`. -/
theorem Wkp.memLp_value_and_memLp_gradient_firstOrder_succ_mul_of_isLipschitzDomain (k : ℕ)
    (hkp : (finrank ℝ F : ℝ≥0∞) ≤ (k + 1) * p)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : Wkp mu Ω p (k + 1)) :
    MemLp (Wkp.value (k + 1) u) ((k + 1) * p) (mu.restrict (Ω : Set F)) ∧
      MemLp (W1p.gradient (Wkp.firstOrder k u)) ((k + 1) * p)
        (mu.restrict (Ω : Set F)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [ENNReal.mul_top (by simp)]
    exact ⟨Lp.memLp _, Lp.memLp _⟩
  rw [← Nat.cast_add_one] at hkp ⊢
  exact Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain k
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hp)
    (ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv hkp).1 hΩ hb u

/-- **Higher-order Sobolev embedding into Lebesgue spaces on bounded Lipschitz domains.** If `Ω`
is a bounded Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`, `1 ≤ p`,
and
`1/q + k/n = 1/p` with `q < ∞`, that is `kp < n`, then inclusion is a continuous linear map
`W^{k,p}(Ω) → L^q(Ω)`. -/
theorem Wkp.exists_lpEmbeddingL_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp mu Ω p k →L[ℝ] Lp ℝ q (mu.restrict (Ω : Set F)),
      ∀ u, T u =ᵐ[mu.restrict (Ω : Set F)] Wkp.value k u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rcases k with _ | k
  · obtain rfl : q = p := by simpa using hexp
    exact ⟨ContinuousLinearMap.id ℝ _, fun u ↦ by simp⟩
  -- The ladder with steps `1/n` down to `W^{1,r}`, `1/r = 1/q + 1/n`, then the first-order
  -- Sobolev embedding `W^{1,r}(Ω) → L^q(Ω)`.
  -- The exponent relation forces `n ≥ 1`, since `p ≠ 0`.
  have : Nontrivial F := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero fun h => ?_)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    simpa [h, hp0] using hexp.symm
  set n : ℝ≥0∞ := (finrank ℝ F : ℝ≥0∞)
  obtain ⟨r, hr, hrinv⟩ := exists_inv_eq_inv_add_of_ne_top hq n⁻¹
  have hrexp : r⁻¹ + k * n⁻¹ = p⁻¹ := by
    rw [hrinv, ← hexp]
    push_cast
    ring
  let _ : Fact (1 ≤ r) := ⟨one_le_of_inv_add_eq_inv hrexp⟩
  obtain ⟨T, hT⟩ := Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) k hr hrexp.ge
    (le_self_add.trans_eq hrexp) hΩ hb
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (mu := mu) hq hrinv.symm hΩ hb
  exact ⟨S.comp T, fun u ↦ (hS (T u)).trans (hT u)⟩

/-- **The higher-order Sobolev inequality on bounded Lipschitz domains.** If `Ω` is a bounded
Lipschitz domain in `F` of dimension `n` with an additive Haar measure `μ`, `1 ≤ p`, and
`1/q + k/n = 1/p` with `q < ∞`, then for every `r ≤ q` there is a constant `C` with
`‖u‖_{L^r(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}`. -/
theorem Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {r : ℝ≥0∞} (hr : r ≤ q) :
    ∃ C : ℝ≥0, ∀ u : Wkp mu Ω p k,
      eLpNorm (Wkp.value k u) r (mu.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT⟩ := Wkp.exists_lpEmbeddingL_of_isLipschitzDomain (mu := mu) k hq hexp hΩ hb
  have hμ : mu.restrict (Ω : Set F) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top.ne
  refine exists_eLpNorm_le_mul_enorm_of_eLpNorm_le hμ hr (K := ‖T‖₊) fun u ↦ ?_
  rw [← eLpNorm_congr_ae (hT u), ← Lp.eNorm_def, ← eNorm_eq_nnNorm]
  exact T.le_opENorm u

/-- **Integrability on bounded Lipschitz domains at higher order.** If `Ω` is a bounded Lipschitz
domain in `F` of dimension `n` with an additive Haar measure `μ`, every `u ∈ W^{k,p}(Ω)` lies in
`L^r(Ω)` for every `r ≤ q`, where `1/q + k/n = 1/p` and `q < ∞`. -/
theorem Wkp.memLp_value_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {r : ℝ≥0∞} (hr : r ≤ q)
    (u : Wkp mu Ω p k) :
    MemLp (Wkp.value k u) r (mu.restrict (Ω : Set F)) := by
  obtain ⟨C, hC⟩ := Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain (mu := mu) k hq hexp hΩ hb hr
  have hfin : C * ‖u‖ₑ < ∞ := by finiteness
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt hfin)

end TauCeti

end
