/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.Basic
public import TauCeti.Probability.RandomSums.Realization

/-!
# Changing the realization and the exponent of random sums

The closed span in `Lᵖ` of the random sums `∑ i, a i • x i` with independent scalar coordinates
`a i` and vector coefficients `x i` in a Banach space depends only on the marginal laws of the
coordinates, up to a linear isometry that preserves coefficients
(`ProbabilityTheory.iIndepFun.firstChaos_changeRealization`). The coordinates need
not be centered, their laws may differ from one another, and the exponent may be infinite.

For coordinates of a common law, two moment multipliers identify the spans in `Lᵖ` and `L^q`,
again preserving coefficients
(`ProbabilityTheory.iIndepFun.firstChaos_changeExponent`). The operator norms
are bounded by the multipliers. For each of the sign, uniform phase and standard Gaussian laws
separately, finite moments of finite sums are comparable. Thus for a fixed choice of law the
spans in `Lᵖ` and `L^q` are isomorphic for `1 ≤ p, q < ∞`.

Both results use `TauCeti.firstChaos.exists_continuousLinearEquiv_of_norm_sum_le`,
which extends a relabelling of finitely supported coefficients by density using Mathlib's
`LinearEquiv.extend`. The two finite-sum bounds ensure that the relabelling respects all
linear relations, even for dependent or zero coordinates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
-/

public section

open MeasureTheory ContinuousLinearMap TauCeti
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω Ω' ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {ν : Measure Ω'} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Comparable finite sums give isomorphic closed spans.** Consider the closed spans
of the elementary tensors `a i ⊗ x` in `Lᵖ(μ; E)` and `b k ⊗ x` in `L^q(ν; E)`, and let `e` match
the two index sets. If the norms of finite sums with the same vector coefficients are bounded by
each other with constants `A` and `B`, then the spans are isomorphic by a map of norm at most
`A` whose inverse has norm at most `B`. It sends `chaosTerm a i x` to `chaosTerm b (e i) x`
and relabels each unconditional expansion by `e`. The measures and index sets are arbitrary,
the exponents may be infinite and the scalar classes may be dependent or zero. -/
theorem firstChaos.exists_continuousLinearEquiv_of_norm_sum_le [CompleteSpace E]
    (a : ι → Lp 𝕜 p μ) (b : κ → Lp 𝕜 q ν) (e : ι ≃ κ) {A B : ℝ≥0}
    (hA : ∀ (s : Finset ι) (x : ι → E),
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b (e i))‖ ≤
        A * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖)
    (hB : ∀ (s : Finset ι) (x : ι → E),
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ ≤
        B * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b (e i))‖) :
    ∃ T : firstChaos a E ≃L[𝕜] firstChaos b E,
      ‖T.toContinuousLinearMap‖₊ ≤ A ∧ ‖T.symm.toContinuousLinearMap‖₊ ≤ B ∧
      (∀ i x, T (chaosTerm a i x) = chaosTerm b (e i) x) ∧
      ∀ (F : firstChaos a E) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          HasSum (fun k ↦ (toSpanSingleton 𝕜 (x (e.symm k))).compLp (b k)) (T F : Lp E q ν) := by
  let R := firstChaos.synthesis a (E := E)
  let S := firstChaos.synthesis b (E := E)
  have hR : DenseRange R := firstChaos.denseRange_synthesis a
  have hS : DenseRange S := firstChaos.denseRange_synthesis b
  let f : (ι →₀ E) ≃ₗ[𝕜] (κ →₀ E) := Finsupp.domLCongr e
  have hf (u : ι →₀ E) : (S (f u) : Lp E q ν) =
      u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (b (e i)) := by
    simp only [S, f, firstChaos.coe_synthesis, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.sum_equivMapDomain]
  have h₁ (u) : ‖S (f u)‖ ≤ A * ‖R u‖ := by
    simpa only [← Submodule.norm_coe, hf, R, firstChaos.coe_synthesis, Finsupp.sum] using
      hA u.support u
  have h₂ (u) : ‖R (f.symm u)‖ ≤ B * ‖S u‖ := by
    obtain ⟨v, rfl⟩ := f.surjective u
    simpa only [LinearEquiv.symm_apply_apply, ← Submodule.norm_coe, hf, R,
      firstChaos.coe_synthesis, Finsupp.sum] using hB v.support v
  let T := f.extend R S hR ⟨A, h₁⟩ hS ⟨B, h₂⟩
  have hT (i : ι) (x : E) : T (chaosTerm a i x) = chaosTerm b (e i) x := by
    rw [← firstChaos.synthesis_single, LinearEquiv.extend_eq, Finsupp.domLCongr_single,
      firstChaos.synthesis_single]
  refine ⟨T, NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_, hT, fun F x ↦ ?_⟩
  · exact opNorm_le_bound _ A.coe_nonneg <| f.norm_extend_le R S A hR h₁ hS ⟨B, h₂⟩
  · exact opNorm_le_bound _ B.coe_nonneg <| f.norm_extend_symm_le R S B hR ⟨A, h₁⟩ hS h₂
  · rw [firstChaos.hasSum_coe_iff a, firstChaos.hasSum_coe_iff b, ← T.hasSum', ← e.hasSum_iff]
    simp only [hT, Function.comp_def, Equiv.symm_apply_apply]

end TauCeti

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure Ω'}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Change of realization.** Let `a` and `b` be independent families of scalar `Lᵖ` coordinates
on two probability spaces, with a bijection `e` of the index sets that matches the marginal laws.
The closed spans of their vector-valued finite sums are linearly isometric. The
isometry sends `chaosTerm a i x` to `chaosTerm b (e i) x` and relabels each unconditional
expansion by `e`, preserving the coefficients. -/
theorem firstChaos_changeRealization
    [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
    [SecondCountableTopology 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    {a : ι → Lp 𝕜 p μ} {b : κ → Lp 𝕜 p ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun k ↦ ⇑(b k)) ν)
    (e : ι ≃ κ) (he : ∀ i, IdentDistrib (a i) (b (e i)) μ ν) :
    ∃ T : firstChaos a E ≃ₗᵢ[𝕜] firstChaos b E,
      (∀ i x, T (chaosTerm a i x) = chaosTerm b (e i) x) ∧
      ∀ (F : firstChaos a E) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          HasSum (fun k ↦ (toSpanSingleton 𝕜 (x (e.symm k))).compLp (b k)) (T F : Lp E p ν) := by
  have h (s : Finset ι) (x : ι → E) :
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ =
        ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b (e i))‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x),
      eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s (fun i ↦ b (e i)) x),
      hi.eLpNorm_finsetSum_smul_eq_of_identDistrib (hj.precomp e.injective) he p x s]
  obtain ⟨T, hT, hT', hterm, hsum⟩ :=
    firstChaos.exists_continuousLinearEquiv_of_norm_sum_le a b e (E := E) (A := 1) (B := 1)
      (fun s x ↦ by simp [h]) (fun s x ↦ by simp [h])
  refine ⟨LinearIsometryEquiv.ofBounds T.toLinearEquiv ?_ ?_, hterm, hsum⟩
  · intro F
    simpa using T.toContinuousLinearMap.le_of_opNorm_le (NNReal.coe_le_coe.mpr hT) F
  · intro G
    simpa using T.symm.toContinuousLinearMap.le_of_opNorm_le (NNReal.coe_le_coe.mpr hT') G

variable [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [NormedSpace 𝕜 E]
  {ρ : Measure 𝕜} {A B : ℝ≥0}

/-- **Change of exponent.** Let `a` in `Lᵖ` and `b` in `L^q` be independent families of scalar
coordinates of a common law `ρ`, possibly on the same probability space. If `A` and `B` are moment
multipliers of `ρ` on `E` from `p` to `q` and from `q` to `p`, then the closed spans
of the vector-valued finite sums are isomorphic. The isomorphism has norm at most `A`, its inverse
has norm at most `B`, and it sends `chaosTerm a i x` to `chaosTerm b i x` while preserving the
coefficients of unconditional expansions. -/
theorem firstChaos_changeExponent [CompleteSpace E]
    {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, HasLaw (a i) ρ μ) (hb : ∀ i, HasLaw (b i) ρ ν)
    (hA : TauCeti.MomentBound ρ E q p A) (hB : TauCeti.MomentBound ρ E p q B) :
    ∃ T : firstChaos a E ≃L[𝕜] firstChaos b E,
      ‖T.toContinuousLinearMap‖₊ ≤ A ∧ ‖T.symm.toContinuousLinearMap‖₊ ≤ B ∧
      (∀ i x, T (chaosTerm a i x) = chaosTerm b i x) ∧
      ∀ (F : firstChaos a E) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (b i)) (T F : Lp E q ν) :=
  firstChaos.exists_continuousLinearEquiv_of_norm_sum_le a b (.refl ι)
    (hi.norm_sum_compLp_toSpanSingleton_le_of_momentBound hj ha hb hA)
    (hj.norm_sum_compLp_toSpanSingleton_le_of_momentBound hi hb ha hB)

end ProbabilityTheory.iIndepFun
