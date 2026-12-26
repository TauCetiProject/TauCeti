/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Equivalences between closed spans of elementary tensors

Let `a i` and `b k` be scalar `Lᵖ` and `L^q` classes, possibly on different measure spaces, with
index sets matched by a bijection. If the finite sums `∑ i, a i ⊗ x i` and `∑ i, b (e i) ⊗ x i`
have comparable norms for all vectors `x i` in a Banach space, then the closed spans of the two
systems of elementary tensors are isomorphic, with the same two constants
(`TauCeti.exists_continuousLinearEquiv_of_norm_sum_compLp_toSpanSingleton_le`).

The isomorphism matches unconditional expansions with the same vector coefficients. The scalar
classes may be linearly dependent or zero: the two estimates force both systems to satisfy the
same linear relations. The estimates may come from equality of laws or from a comparison of
moments, so this passes finite inequalities for random sums to their completions.

The construction extends the relabelling of finitely supported coefficient families by density,
using Mathlib's `LinearEquiv.extend`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.3, pp. 26–28.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω Ω' ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {ν : Measure Ω'} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {a : ι → Lp 𝕜 p μ} {b : κ → Lp 𝕜 q ν}

/-- Finite synthesis `u ↦ ∑ i, a i ⊗ u i` as a linear map. -/
private noncomputable def synthesis (a : ι → Lp 𝕜 p μ) : (ι →₀ E) →ₗ[𝕜] Lp E p μ :=
  Finsupp.lsum 𝕜 fun i ↦ ((lsmul 𝕜 𝕜).flip.compLpₗ₂ p μ).flip (a i)

omit [Fact (1 ≤ p)] in
private theorem synthesis_apply (a : ι → Lp 𝕜 p μ) (u : ι →₀ E) :
    synthesis a u = u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i) := by
  simp only [synthesis, Finsupp.lsum_apply, Finsupp.sum, LinearMap.flip_apply,
    compLpₗ₂_apply, compLpₗ_apply, lsmul_flip_apply]

private theorem eq_rangeClosure_synthesis {C : Submodule 𝕜 (Lp E p μ)}
    (hC : (C : Set (Lp E p μ)) = closure (Set.range fun u : ι →₀ E ↦
      u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i))) :
    C = (synthesis a (E := E)).rangeClosure := by
  ext F
  rw [← SetLike.mem_coe, hC, LinearMap.mem_rangeClosure_iff, funext (synthesis_apply a)]

private theorem coe_toRangeClosure_single (i : ι) (x : E) :
    ((synthesis a (E := E)).toRangeClosure (Finsupp.single i x) : Lp E p μ) =
      (toSpanSingleton 𝕜 x).compLp (a i) := by
  rw [LinearMap.coe_toRangeClosure, synthesis_apply, Finsupp.sum_single_index]
  rw [toSpanSingleton_zero, zero_compLp]

/-- An expansion in elementary tensors converges in `Lᵖ` exactly when it converges in the closed
span. -/
private theorem hasSum_iff_toRangeClosure (x : ι → E) (F : (synthesis a (E := E)).rangeClosure) :
    HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
      HasSum (fun i ↦ (synthesis a).toRangeClosure (Finsupp.single i (x i))) F := by
  simp only [← coe_toRangeClosure_single]
  exact Topology.IsInducing.subtypeVal.hasSum_iff
    (g := (synthesis a (E := E)).rangeClosure.subtype) _ F

/-- **Comparable finite sums give isomorphic closed spans.** Let `C` and `D` be the closed spans
of the elementary tensors `a i ⊗ x` in `Lᵖ(μ; E)` and `b k ⊗ x` in `L^q(ν; E)`, and let `e` match
the two index sets. If the norms of finite sums with the same vector coefficients are bounded by
each other with constants `A` and `B`, then there is an isomorphism `C ≃ D` whose norm is at most
`A` and whose inverse has norm at most `B`. It sends each unconditional expansion to the
expansion with the same coefficients, relabelled by `e`. The measures and index sets are
arbitrary, the exponents may be infinite and the scalar classes may be dependent or zero. -/
theorem exists_continuousLinearEquiv_of_norm_sum_compLp_toSpanSingleton_le [CompleteSpace E]
    (e : ι ≃ κ) {A B : ℝ≥0}
    (hA : ∀ (s : Finset ι) (x : ι → E),
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b (e i))‖ ≤
        A * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖)
    (hB : ∀ (s : Finset ι) (x : ι → E),
      ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (a i)‖ ≤
        B * ‖∑ i ∈ s, (toSpanSingleton 𝕜 (x i)).compLp (b (e i))‖)
    {C : Submodule 𝕜 (Lp E p μ)} {D : Submodule 𝕜 (Lp E q ν)}
    (hC : (C : Set (Lp E p μ)) = closure (Set.range fun u : ι →₀ E ↦
      u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (a i)))
    (hD : (D : Set (Lp E q ν)) = closure (Set.range fun u : κ →₀ E ↦
      u.sum fun k x ↦ (toSpanSingleton 𝕜 x).compLp (b k))) :
    ∃ T : C ≃L[𝕜] D, ‖T.toContinuousLinearMap‖₊ ≤ A ∧ ‖T.symm.toContinuousLinearMap‖₊ ≤ B ∧
      ∀ (F : C) (x : ι → E),
        HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) (F : Lp E p μ) ↔
          HasSum (fun k ↦ (toSpanSingleton 𝕜 (x (e.symm k))).compLp (b k)) (T F : Lp E q ν) := by
  obtain rfl := eq_rangeClosure_synthesis hC
  obtain rfl := eq_rangeClosure_synthesis hD
  let R := synthesis a (E := E)
  let S := synthesis b (E := E)
  let f : (ι →₀ E) ≃ₗ[𝕜] (κ →₀ E) := Finsupp.domLCongr e
  have hS (u : ι →₀ E) : S (f u) = u.sum fun i x ↦ (toSpanSingleton 𝕜 x).compLp (b (e i)) := by
    simp only [S, f, synthesis_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.sum_equivMapDomain]
  have h₁ (u) : ‖S.toRangeClosure (f u)‖ ≤ A * ‖R.toRangeClosure u‖ := by
    simpa only [LinearMap.norm_toRangeClosure, hS, R, synthesis_apply] using! hA u.support u
  have h₂ (u) : ‖R.toRangeClosure (f.symm u)‖ ≤ B * ‖S.toRangeClosure u‖ := by
    obtain ⟨v, rfl⟩ := f.surjective u
    simpa only [LinearMap.norm_toRangeClosure, hS, R, synthesis_apply,
      LinearEquiv.symm_apply_apply] using! hB v.support v
  let T := f.extend R.toRangeClosure S.toRangeClosure R.denseRange_toRangeClosure ⟨A, h₁⟩
    S.denseRange_toRangeClosure ⟨B, h₂⟩
  refine ⟨T, NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_, fun F x ↦ ?_⟩
  · exact opNorm_le_bound _ A.coe_nonneg <| f.norm_extend_le R.toRangeClosure S.toRangeClosure A
      R.denseRange_toRangeClosure h₁ S.denseRange_toRangeClosure ⟨B, h₂⟩
  · exact opNorm_le_bound _ B.coe_nonneg <| f.norm_extend_symm_le R.toRangeClosure
      S.toRangeClosure B R.denseRange_toRangeClosure ⟨A, h₁⟩ S.denseRange_toRangeClosure h₂
  · have hT (i : ι) : T (R.toRangeClosure (Finsupp.single i (x i))) =
        S.toRangeClosure (Finsupp.single (e i) (x i)) := by
      simp only [T, f, LinearEquiv.extend_eq, Finsupp.domLCongr_single]
    simp only [R, S] at hT
    rw [hasSum_iff_toRangeClosure, hasSum_iff_toRangeClosure, ← T.hasSum', ← e.hasSum_iff]
    simp only [hT, Function.comp_def, Equiv.symm_apply_apply]

end TauCeti
