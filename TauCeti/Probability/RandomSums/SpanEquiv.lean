/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.MeasureTheory.Function.Lp.SpanEquiv
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import Mathlib.Probability.IdentDistribIndep
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.RandomSums.Realization

/-!
# Changing the realization and the exponent of random sums

The closed span in `Lᵖ` of the random sums `∑ i, a i • x i` with independent scalar coordinates
`a i` and vector coefficients `x i` in a Banach space depends only on the marginal laws of the
coordinates, up to a linear isometry that preserves coefficients
(`ProbabilityTheory.iIndepFun.exists_linearIsometryEquiv_of_identDistrib`). The coordinates need
not be centered, their laws may differ from one another, and the exponent may be infinite.

For coordinates of a common law, two moment multipliers identify the spans in `Lᵖ` and `L^q`,
again preserving coefficients
(`ProbabilityTheory.iIndepFun.exists_continuousLinearEquiv_of_momentBound`). The operator norms
are bounded by the multipliers. For independent signs, uniform phases and standard Gaussians all
finite moments of finite sums are comparable, so their spans in `Lᵖ` for `1 ≤ p < ∞` are all
isomorphic.

As in `TauCeti.Probability.RandomSums.Expansion`, a closed span is the closure of the range of
finite synthesis, and an expansion is an unconditional sum in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure Ω'}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ p)] in
/-- Finite sums with the same coefficients and identically distributed independent coordinates
have equal norms. -/
private theorem norm_sum_compLp_toSpanSingleton_eq_of_identDistrib
    [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
    [SecondCountableTopology 𝕜] [NormedSpace 𝕜 E] {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 p ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (he : ∀ i, IdentDistrib (a i) (b i) μ ν) (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ =
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b i)‖ := by
  borelize E
  have hm : Measurable fun z : s → 𝕜 ↦ ∑ i, z i • x i :=
    (by fun_prop : StronglyMeasurable _).measurable
  have hsum := (IdentDistrib.pi (fun i : s ↦ he i) (hi.restrict s) (hj.restrict s)).comp hm
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x),
    eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s b x)]
  simpa only [← Finset.sum_coe_sort s, Function.comp_def] using
    congrArg ENNReal.toReal (hsum.eLpNorm_eq p)

/-- **Change of realization.** Let `a` and `b` be independent families of scalar `Lᵖ` coordinates
on two probability spaces, with a bijection `e` of the index sets that matches the marginal laws.
The closed spans `C` and `D` of their vector-valued finite sums are linearly isometric. The
isometry sends each unconditional expansion to the expansion with the same coefficients,
moved from `i` to `e i`. -/
theorem exists_linearIsometryEquiv_of_identDistrib
    [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
    [SecondCountableTopology 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    {a : ι → Lp 𝕜 p μ} {b : κ → Lp 𝕜 p ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun k ↦ ⇑(b k)) ν)
    (e : ι ≃ κ) (he : ∀ i, IdentDistrib (a i) (b (e i)) μ ν)
    {C : Submodule 𝕜 (Lp E p μ)} {D : Submodule 𝕜 (Lp E p ν)}
    (hC : (C : Set (Lp E p μ)) = closure (Set.range fun u : ι →₀ E ↦
      u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i)))
    (hD : (D : Set (Lp E p ν)) = closure (Set.range fun u : κ →₀ E ↦
      u.sum fun k x ↦ (toSpanSingleton 𝕜 x).compLp (b k))) :
    ∃ T : C ≃ₗᵢ[𝕜] D, ∀ (F : C) (x : ι → E),
      HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
        HasSum (fun k ↦ (toSpanSingleton 𝕜 (x (e.symm k))).compLp (b k)) (T F : Lp E p ν) := by
  have h (s : Finset ι) (x : ι → E) :=
    norm_sum_compLp_toSpanSingleton_eq_of_identDistrib hi (hj.precomp e.injective) he s x
  obtain ⟨T, hT, hT', hsum⟩ :=
    TauCeti.exists_continuousLinearEquiv_of_norm_sum_compLp_toSpanSingleton_le e (A := 1) (B := 1)
      (fun s x ↦ by simp [h]) (fun s x ↦ by simp [h]) hC hD
  refine ⟨⟨T.toLinearEquiv, fun F ↦ le_antisymm ?_ ?_⟩, hsum⟩
  · simpa using T.toContinuousLinearMap.le_of_opNorm_le (NNReal.coe_le_coe.mpr hT) F
  · simpa using T.symm.toContinuousLinearMap.le_of_opNorm_le (NNReal.coe_le_coe.mpr hT') (T F)

variable [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [NormedSpace 𝕜 E]
  {ρ : Measure 𝕜} {A B : ℝ≥0}

/-- A finite sum of independent coordinates of law `ρ` has the product-law coefficient norm. -/
private theorem eNorm_sum_compLp_toSpanSingleton_eq_lawNorm {a : ι → Lp 𝕜 p μ}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (ha : ∀ i, HasLaw (a i) ρ μ)
    (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ₑ = ρ.lawNorm p (fun i : s ↦ x i) := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x)]
  simpa only [← Finset.sum_coe_sort s, Finset.restrict_def] using
    (hi.restrict s).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ ha i) p (fun i : s ↦ x i)

private theorem norm_sum_compLp_toSpanSingleton_le_of_momentBound
    {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, HasLaw (a i) ρ μ) (hb : ∀ i, HasLaw (b i) ρ ν)
    (hA : TauCeti.MomentBound ρ E q p A) (s : Finset ι) (x : ι → E) :
    ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b i)‖ ≤
      A * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, _⟩
  · simp
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (ha i).isProbabilityMeasure_iff.1 inferInstance
  have h : ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b i)‖ₑ ≤
      A * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ₑ := by
    rw [eNorm_sum_compLp_toSpanSingleton_eq_lawNorm hj hb,
      eNorm_sum_compLp_toSpanSingleton_eq_lawNorm hi ha, Measure.lawNorm_def, Measure.lawNorm_def]
    exact hA.eLpNorm_sum_smul_le fun i : s ↦ x i
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
    ENNReal.toReal_mono (by finiteness) h

/-- **Change of exponent.** Let `a` in `Lᵖ` and `b` in `L^q` be independent families of scalar
coordinates of a common law `ρ`, possibly on the same probability space. If `A` and `B` are moment
multipliers of `ρ` on `E` from `p` to `q` and from `q` to `p`, then the closed spans `C` and `D`
of the vector-valued finite sums are isomorphic. The isomorphism has norm at most `A`, its inverse
has norm at most `B`, and unconditional expansions keep their coefficients. -/
theorem exists_continuousLinearEquiv_of_momentBound [CompleteSpace E]
    {a : ι → Lp 𝕜 p μ} {b : ι → Lp 𝕜 q ν}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) (hj : iIndepFun (fun i ↦ ⇑(b i)) ν)
    (ha : ∀ i, HasLaw (a i) ρ μ) (hb : ∀ i, HasLaw (b i) ρ ν)
    (hA : TauCeti.MomentBound ρ E q p A) (hB : TauCeti.MomentBound ρ E p q B)
    {C : Submodule 𝕜 (Lp E p μ)} {D : Submodule 𝕜 (Lp E q ν)}
    (hC : (C : Set (Lp E p μ)) = closure (Set.range fun u : ι →₀ E ↦
      u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i)))
    (hD : (D : Set (Lp E q ν)) = closure (Set.range fun u : ι →₀ E ↦
      u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (b i))) :
    ∃ T : C ≃L[𝕜] D, ‖T.toContinuousLinearMap‖₊ ≤ A ∧ ‖T.symm.toContinuousLinearMap‖₊ ≤ B ∧
      ∀ (F : C) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (b i)) (T F : Lp E q ν) :=
  TauCeti.exists_continuousLinearEquiv_of_norm_sum_compLp_toSpanSingleton_le (.refl ι)
    (norm_sum_compLp_toSpanSingleton_le_of_momentBound hi hj ha hb hA)
    (norm_sum_compLp_toSpanSingleton_le_of_momentBound hj hi hb ha hB) hC hD

end ProbabilityTheory.iIndepFun
