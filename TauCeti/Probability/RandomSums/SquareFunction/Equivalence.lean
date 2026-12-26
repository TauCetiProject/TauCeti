/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.SequenceValued
public import TauCeti.Probability.RandomSums.Expansion
public import TauCeti.Probability.RandomSums.Realization
public import TauCeti.Probability.RandomSums.SquareFunction.MomentBound
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The square-function isomorphism for random sums

For independent centred scalar coordinates of a common law with second absolute moment one,
the two finite square-function bounds identify the closed span of random sums with coefficients
in `Lˢ(μ; H)` with `Lˢ(μ; ℓ²(ι; H))`. Here `H` is a Hilbert space, possibly the scalar field.
The bounds on the isomorphism and its inverse are the original moment multipliers on `H`.

`ProbabilityTheory.iIndepFun.exists_continuousLinearEquiv_lp_two` characterizes the image
of every unconditional expansion coordinate by coordinate. Each coordinate has its own null
set, so the result applies even to uncountable families. The spatial measure is arbitrary.

The construction uses Mathlib's `LinearEquiv.extend` on finitely supported families, with
`TauCeti.squareFunctionNorm_le_mul_lawNorm` and `TauCeti.lawNorm_le_mul_squareFunctionNorm`
as the two continuity estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.3, pp. 28–29.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {A ι 𝕜 H : Type*} [MeasurableSpace A] {μ : Measure A} {s : ℝ≥0∞}
  [Fact (1 ≤ s)] [NormedAddCommGroup H]

/-- The norm of finitely many functions placed in distinct coordinates of `ℓ²` is their
square-function norm. The ambient index type can be infinite. -/
theorem Finset.eNorm_sum_compLp_single_eq_squareFunctionNorm
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 H] [DecidableEq ι]
    (t : Finset ι) (x : ι → Lp H s μ) :
    ‖∑ i ∈ t, (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i).compLp (x i)‖ₑ =
      TauCeti.squareFunctionNorm μ s (fun i : t ↦ x i) := by
  let S := lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2
  rw [Lp.eNorm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _), TauCeti.squareFunctionNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_fun_finsetSum t (fun i ↦ (S i).compLp (x i)),
    (Filter.eventually_all_finset t).2 (fun i _ ↦ (S i).coeFn_compLp (x i))] with a ha hi
  rw [ha, Finset.sum_congr rfl hi]
  simp only [S, lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_coe_sort t (fun i ↦ ‖x i a‖ ^ 2), ← lp.norm_sum_single_sq
    (E := fun _ : ι ↦ H) (fun i ↦ x i a), Real.sqrt_sq (norm_nonneg _)]

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [InnerProductSpace 𝕜 H]
  {ν : Measure 𝕜} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : ι → Lp 𝕜 p P} {a b : ℝ≥0}

open TauCeti

private theorem squareFunction_bounds [DecidableEq ι]
    (hi : iIndepFun (fun i ↦ ⇑(ξ i)) P) (hξ : ∀ i, HasLaw (ξ i) ν P)
    (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hs : s ≠ ∞)
    (ha : MomentBound ν H 2 (min p s) a) (hb : MomentBound ν H (max p s) 2 b)
    (t : Finset ι) (x : ι → Lp H s μ) :
    let U := ∑ i ∈ t, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (ξ i)
    let V := ∑ i ∈ t, (lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i).compLp (x i)
    ‖V‖ ≤ a * ‖U‖ ∧ ‖U‖ ≤ b * ‖V‖ := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨i, _⟩
  · simp
  have := hi.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hξ i).isProbabilityMeasure_iff.1 inferInstance
  intro U V
  have hU : ‖U‖ₑ = ν.lawNorm p (fun i : t ↦ x i) := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp t ξ x)]
    simpa only [← Finset.sum_coe_sort t, Finset.restrict_def] using
      (hi.restrict t).eLpNorm_sum_smul_eq_lawNorm (fun i ↦ hξ i) p (fun i : t ↦ x i)
  have hV : ‖V‖ₑ = squareFunctionNorm μ s (fun i : t ↦ x i) :=
    t.eNorm_sum_compLp_single_eq_squareFunctionNorm x
  have h₁ : ‖V‖ₑ ≤ a * ‖U‖ₑ := by
    rw [hU, hV]
    exact squareFunctionNorm_le_mul_lawNorm hs h0 h2 ha _
  have h₂ : ‖U‖ₑ ≤ b * ‖V‖ₑ := by
    rw [hU, hV]
    exact lawNorm_le_mul_squareFunctionNorm hs h0 h2 hb _
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
    And.intro (ENNReal.toReal_mono (by finiteness) h₁) (ENNReal.toReal_mono (by finiteness) h₂)

variable {C : Submodule 𝕜 (Lp (Lp H s μ) p P)}

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private theorem hasSum_iff_evalCLM_compLp [DecidableEq ι]
    (T : C ≃L[𝕜] Lp (lp (fun _ : ι ↦ H) 2) s μ)
    (hT : ∀ i x, (T.symm ((lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i).compLp x)).val =
      (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (ξ i))
    (F : C) (hF : ∃ y : ι → Lp H s μ,
      HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (y i)).compLp (ξ i)) F.val)
    (x : ι → Lp H s μ) :
    HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (ξ i)) F.val ↔
      ∀ i, ∀ᵐ t ∂μ, T F t i = x i t := by
  let S := lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2
  have coord (y : ι → Lp H s μ)
      (hy : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (y i)).compLp (ξ i)) F.val)
      (i : ι) : ∀ᵐ t ∂μ, T F t i = y i t := by
    have h : HasSum (fun j ↦ (S j).compLp (y j)) (T F) := by
      rw [← T.symm.hasSum', ContinuousLinearEquiv.symm_apply_apply,
        ← Topology.IsInducing.subtypeVal.hasSum_iff (g := C.subtype)]
      exact hy.congr_fun fun j ↦ hT j (y j)
    have he := (lp.evalCLM 𝕜 (fun _ : ι ↦ H) 2 i).coeFn_compLp (T F)
    rw [h.evalCLM_compLp_single i] at he
    filter_upwards [he] with t ht
    exact ht.symm
  refine ⟨coord x, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hF
  have hxy : x = y := by
    funext i
    apply Lp.ext
    filter_upwards [hx i, coord y hy i] with t ht ht'
    exact ht.symm.trans ht'
  rwa [hxy]

/-- **Square-function isomorphism.** For independent scalar coordinates with a common centred
law of second absolute moment one, the closed span `C` of finite random sums with coefficients
in `Lˢ(μ; H)` is isomorphic to `Lˢ(μ; ℓ²(ι; H))`. The two moment multipliers bound the operator
norms in the indicated directions. A family is an unconditional expansion of `F` exactly when
each of its coefficients agrees almost everywhere with the corresponding coordinate of `T F`. -/
theorem exists_continuousLinearEquiv_lp_two [CompleteSpace H]
    (hi : iIndepFun (fun i ↦ ⇑(ξ i)) P) (hξ : ∀ i, HasLaw (ξ i) ν P)
    (h0 : ∫ z, z ∂ν = 0) (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hs : s ≠ ∞)
    (ha : MomentBound ν H 2 (min p s) a) (hb : MomentBound ν H (max p s) 2 b)
    (hC : (C : Set (Lp (Lp H s μ) p P)) = closure (Set.range (fun u : ι →₀ Lp H s μ ↦
      u.sum fun i x ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (ξ i)))) :
    ∃ T : C ≃L[𝕜] Lp (lp (fun _ : ι ↦ H) 2) s μ,
      ‖T.toContinuousLinearMap‖₊ ≤ a ∧ ‖T.symm.toContinuousLinearMap‖₊ ≤ b ∧
      ∀ (F : C) (x : ι → Lp H s μ),
        HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (ξ i)) F.val ↔
          ∀ i, ∀ᵐ t ∂μ, T F t i = x i t := by
  classical
  let U (i : ι) : Lp H s μ →L[𝕜] Lp (Lp H s μ) p P :=
    ((ContinuousLinearMap.lsmul 𝕜 𝕜).flip.compLpL₂ p P).flip (ξ i)
  have hU (i : ι) (x : Lp H s μ) :
      U i x = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (ξ i) := by
    simp only [U, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply,
      ContinuousLinearMap.lsmul_flip_apply]
  let R := Finsupp.lsum 𝕜 fun i ↦ (U i).toLinearMap
  have hR : C = R.rangeClosure := by
    apply SetLike.coe_injective
    rw [hC, LinearMap.rangeClosure, Submodule.topologicalClosure_coe, LinearMap.coe_range]
    simp only [R, Finsupp.coe_lsum, ContinuousLinearMap.coe_coe, Finsupp.sum, hU]
  subst C
  let S := Finsupp.lsum 𝕜 fun i ↦
    ((lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ H) 2 i).compLpL s μ).toLinearMap
  have hd : DenseRange S := Lp.denseRange_lsum_compLpL_single hs ENNReal.ofNat_ne_top
  have h (u : ι →₀ Lp H s μ) :
      ‖S u‖ ≤ a * ‖R.toRangeClosure u‖ ∧ ‖R.toRangeClosure u‖ ≤ b * ‖S u‖ := by
    simp only [LinearMap.norm_toRangeClosure, S, R, Finsupp.lsum_apply, Finsupp.sum,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.compLpL_apply, hU]
    exact squareFunction_bounds hi hξ h0 h2 hs ha hb u.support u
  -- Extend the identity on the common space of finite coefficient families.
  let e := LinearEquiv.refl 𝕜 (ι →₀ Lp H s μ)
  let T := e.extend R.toRangeClosure S R.denseRange_toRangeClosure ⟨a, fun u ↦ (h u).1⟩
    hd ⟨b, fun u ↦ (h u).2⟩
  refine ⟨T, NNReal.coe_le_coe.mp ?_, NNReal.coe_le_coe.mp ?_, fun F ↦ ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ a.coe_nonneg
    exact e.norm_extend_le R.toRangeClosure S a R.denseRange_toRangeClosure
      (fun u ↦ (h u).1) hd ⟨b, fun u ↦ (h u).2⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ b.coe_nonneg
    exact e.norm_extend_symm_le R.toRangeClosure S b R.denseRange_toRangeClosure
      ⟨a, fun u ↦ (h u).1⟩ hd (fun u ↦ (h u).2)
  · refine hasSum_iff_evalCLM_compLp T (ξ := ξ) ?_ F ?_
    · intro i x
      have hTS (u) : T.symm (S u) = R.toRangeClosure u := by simp [T, e]
      simpa only [LinearMap.coe_toRangeClosure, S, R, Finsupp.lsum_single,
        ContinuousLinearMap.coe_coe, ContinuousLinearMap.compLpL_apply, hU] using
        congrArg Subtype.val (hTS (Finsupp.single i x))
    · -- The expansion theorem uses the canonical Borel structure on the scalar field.
      obtain rfl : ‹MeasurableSpace 𝕜› = RCLike.measurableSpace := BorelSpace.measurable_eq
      apply (hi.mem_closure_range_compLp_toSpanSingleton_iff
        (fun i ↦ (hξ i).integral_eq.trans h0)).1
      rw [← hC]
      exact F.property

end ProbabilityTheory.iIndepFun
