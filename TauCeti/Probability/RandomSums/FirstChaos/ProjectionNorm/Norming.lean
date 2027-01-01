/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Law
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.RandomSums.FirstChaos.Multiplier
import TauCeti.Probability.RandomSums.FiniteSpace

/-!
# Projection norms on norming subspaces

Let `J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X` have norming range, so evaluation embeds `X` isometrically
in the dual of `Y`. The finite projection constant for independent coordinates in `X` equals
the constant for the conjugate law in `Y` at the conjugate exponent. The same constant
bounds the norm of every coefficient sum by the dual test restricted to `Y`.

We use the operator norm of `TauCeti.BiorthogonalAt.truncation` on the Banach space side
and the coefficient formula on the other side. The latter makes sense even when `Y`
is incomplete. The key point is that moments of a simple function with values in the
canonical image of `Y` in its bidual still belong to that image.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 109–113.
-/

public section

open MeasureTheory ProbabilityTheory NormedSpace
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι 𝕜 X Y : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}

/-- Weighted moments of a simple function after a linear map still lift to the
domain, even when the image is not closed. -/
private theorem exists_integral_smul_map {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedSpace 𝕜 Z] (L : Y →ₗ[𝕜] Z) (g : SimpleFunc Ω Y) (c : Ω → 𝕜) :
    ∃ y, ∫ ω, c ω • L (g ω) ∂μ = L y := by
  let S := Submodule.span 𝕜 (Set.range (g.map L))
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (g.map L).finite_range
  have hsub : S ≤ LinearMap.range L :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun ω ↦ ⟨g ω, rfl⟩)
  have hmem : ∫ ω, c ω • L (g ω) ∂μ ∈ S :=
    integral_mem_of_isClosed S.isClosed_of_finiteDimensional <|
      .of_forall fun ω ↦ S.smul_mem _ (Submodule.subset_span ⟨ω, rfl⟩)
  obtain ⟨y, hy⟩ := hsub hmem
  exact ⟨y, hy.symm⟩

/-- A bound for the coefficient sums of the conjugated tests by their dual tests on
`Y` implies the transposed bound on `Y⋆`, using only the canonical copy of `Y` for testing.
Neither reflexivity nor completeness of `Y` is needed. -/
theorem jointSumNorm_le_mul_jointDualNorm_of_forall [SigmaFinite μ]
    (h : BiorthogonalAt a b p μ) {K : ℝ≥0∞}
    (hK : ∀ y : ι → Y, jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y ≤
      K * jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)))
    (z : ι → StrongDual 𝕜 Y) :
    jointSumNorm a p μ z ≤ K * jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ z := by
  let I := inclusionInDoubleDual 𝕜 Y
  rw [jointSumNorm_def]
  refine (memLp_sum_smul_const h.memLp_left z).aestronglyMeasurable
    |>.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p.conjExponent)
      fun g hg ↦ ?_
  let G := g.map I
  have he : eLpNorm G p.conjExponent μ = eLpNorm g p.conjExponent μ :=
    (inclusionInDoubleDualLi 𝕜 (E := Y)).eLpNorm_comp g _ _
  have hm : MemLp G p.conjExponent μ := by
    have hp : 1 ≤ p.conjExponent := ENNReal.HolderConjugate.one_le p.conjExponent p
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp), he]
    exact (SimpleFunc.memLp_of_integrable hg _).eLpNorm_lt_top
  choose y hy using fun i ↦ exists_integral_smul_map (μ := μ)
    (Z := StrongDual 𝕜 (StrongDual 𝕜 Y)) I.toLinearMap g (a i)
  have hy' (i : ι) : ∫ ω, a i ω • G ω ∂μ = inclusionInDoubleDual 𝕜 Y (y i) := hy i
  have hpair := sum_integral_smul_apply h.memLp_left hm z
  simp only [hy', dual_def] at hpair
  simp only [G, SimpleFunc.map_apply, I, dual_def] at hpair
  rw [← hpair, mul_comm K, mul_assoc]
  refine (enorm_sum_apply_le_jointDualNorm_mul_jointSumNorm (h.jointDualNorm_conj_ne_top z)
    (jointSumNorm_ne_top (fun i ↦ (h.memLp_right i).star) y)).trans ?_
  exact mul_le_mul' le_rfl ((hK y).trans (mul_le_mul' le_rfl
    ((jointDualNorm_le_eLpNorm h.memLp_left hm hy').trans_eq he)))

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- Every isometric subspace of the dual inherits the conjugate coefficient bound.
The denominator tests against the entire dual of `Y`, even when `Y` does not norm `X`. -/
theorem jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry [SigmaFinite μ]
    (h : BiorthogonalAt a b p μ) (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (y : ι → Y) :
    jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y ≤
      ‖h.truncation X Finset.univ‖ₑ * jointDualNorm a p μ
        (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)) := by
  have he : jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ (J ∘ y) =
      jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y := by
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    exact J.eLpNorm_comp _ _ _
  rw [← he]
  refine (h.jointSumNorm_conj_le_enorm_truncation_mul_jointDualNorm
    (.inr fun s hs h0 ↦ ?_) (J ∘ y)).trans (mul_le_mul' le_rfl ?_)
  · obtain ⟨t, ht, hts, ht0, htf⟩ := Measure.exists_subset_measure_lt_top hs (pos_iff_ne_zero.2 h0)
    exact ⟨t, hts, ht, ht0.ne', htf⟩
  refine jointDualNorm_le_iff.2 fun x hx ↦ ?_
  have hle : jointSumNorm a p μ (J.toContinuousLinearMap.flip ∘ x) ≤ 1 := by
    refine le_trans ?_ hx
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    refine J.toContinuousLinearMap.flip.eLpNorm_comp_le.trans (mul_le_of_le_one_left' ?_)
    rw [ContinuousLinearMap.opENorm_flip, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 J.norm_toContinuousLinearMap_le
  simpa only [Function.comp_apply, dual_def, ContinuousLinearMap.flip_apply,
    LinearIsometry.coe_toContinuousLinearMap] using enorm_sum_apply_le_jointDualNorm
      (f := fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)) hle

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- The coefficient norm on `X` is bounded by the dual test restricted to the norming
subspace `J(Y)`, with the same constant as in the conjugate coefficient bound on `Y`. -/
theorem jointSumNorm_le_mul_jointDualNorm_of_norming [SigmaFinite μ]
    (h : BiorthogonalAt a b p μ) (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X)
    (hJ : Isometry J.toContinuousLinearMap.flip) {K : ℝ≥0∞}
    (hK : ∀ y : ι → Y, jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y ≤
      K * jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i))) (x : ι → X) :
    jointSumNorm a p μ x ≤ K * jointDualNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ
      (J.toContinuousLinearMap.flip ∘ x) := by
  have he : jointSumNorm a p μ (J.toContinuousLinearMap.flip ∘ x) = jointSumNorm a p μ x := by
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    exact hJ.eLpNorm_comp_of_map_zero (map_zero _) _ _ _
  rw [← he]
  exact h.jointSumNorm_le_mul_jointDualNorm_of_forall hK _

/-- **Projection bounds on a norming subspace.** The norm of the finite projection on `X`
is at most `K` exactly when the conjugated coefficient sums on `Y` satisfy the dual test with
constant `K`. The norming assumption says that evaluation is an isometry from `X` to `Y⋆`. -/
theorem enorm_truncation_le_iff_of_norming [SigmaFinite μ]
    (h : BiorthogonalAt a b p μ) (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X)
    (hJ : Isometry J.toContinuousLinearMap.flip) {K : ℝ≥0∞} :
    ‖h.truncation X Finset.univ‖ₑ ≤ K ↔
      ∀ y : ι → Y, jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y ≤
        K * jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)) := by
  refine ⟨fun hK y ↦ (h.jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry J y).trans
    (mul_le_mul' hK le_rfl), fun hK ↦ ?_⟩
  let e : ι ≃ ↥(Finset.univ : Finset ι) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have he (i : ι) : (e i : ι) = i := rfl
  refine h.enorm_truncation_le_of_forall_jointSumNorm_le e fun x ↦ ?_
  simp only [he]
  refine (h.jointSumNorm_le_mul_jointDualNorm_of_norming J hJ hK x).trans
    (mul_le_mul' le_rfl ?_)
  refine jointDualNorm_le_iff.2 fun y hy ↦ ?_
  have hle : jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ (J ∘ y) ≤ 1 := by
    refine le_trans ?_ hy
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    exact (J.eLpNorm_comp _ _ _).le
  simpa only [Function.comp_apply, dual_def, ContinuousLinearMap.flip_apply,
    LinearIsometry.coe_toContinuousLinearMap] using enorm_sum_apply_le_jointDualNorm
      (f := fun i ↦ inclusionInDoubleDual 𝕜 X (x i)) hle

/-- **The exact conjugate constant.** The projection norm on `X` equals the best
coefficient bound on any norming subspace of its dual, with coordinates and tests
interchanged and conjugated. -/
theorem enorm_truncation_eq_iSup_of_norming [SigmaFinite μ]
    (h : BiorthogonalAt a b p μ) (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X)
    (hJ : Isometry J.toContinuousLinearMap.flip) :
    ‖h.truncation X Finset.univ‖ₑ = ⨆ y : ι → Y,
      jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ y /
        jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (y i)) := by
  have hle := h.jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry J
  refine le_antisymm ((h.enorm_truncation_le_iff_of_norming J hJ).2 fun y ↦ ?_)
    (iSup_le fun y ↦ ENNReal.div_le_of_le_mul (hle y))
  have hf (f : ι → StrongDual 𝕜 (StrongDual 𝕜 Y)) : jointDualNorm a p μ f ≠ ∞ :=
    ne_top_of_le_ne_top (h.memLp_sum_conj_smul f).eLpNorm_ne_top
      (jointDualNorm_le_eLpNorm h.memLp_left (h.memLp_sum_conj_smul f)
        (h.integral_smul_sum_conj_smul f))
  refine (ENNReal.div_mul_cancel' (fun h0 ↦ ?_) fun ht ↦
    absurd ht (hf fun i ↦ inclusionInDoubleDual 𝕜 Y (y i))).ge.trans ?_
  · simpa [h0] using hle y
  · gcongr
    exact le_iSup (fun w : ι → Y ↦ jointSumNorm (fun i ω ↦ conj (b i ω)) p.conjExponent μ w /
      jointDualNorm a p μ (fun i ↦ inclusionInDoubleDual 𝕜 Y (w i))) y

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- **Norming subspaces for independent coordinates.** The projection norm at law `ν`
on `X` equals the coefficient constant at law `ν.map star` on `Y` and the conjugate exponent.
For symmetric laws the two laws agree. -/
theorem enorm_truncation_eq_iSup_lawNorm_of_norming (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) :
    ‖h.truncation X Finset.univ‖ₑ = ⨆ y : ι → Y, (ν.map star).lawNorm p.conjExponent y /
      ⨆ (z : ι → StrongDual 𝕜 Y) (_ : ν.lawNorm p z ≤ 1), ‖∑ i, z i (y i)‖ₑ := by
  have := hi.isProbabilityMeasure
  have h₁ := hi.jointSumNorm_comp_eq_lawNorm (X := StrongDual 𝕜 Y) Function.injective_id ha p
  have h₂ := hi.jointSumNorm_conj_comp_eq_lawNorm (X := Y) Function.injective_id ha p.conjExponent
  simp only [id_eq] at h₁ h₂
  rw [h.enorm_truncation_eq_iSup_of_norming J hJ]
  simp only [jointDualNorm_def, h₁, h₂, dual_def]

/-- For independent coordinates the dual test can be restricted to any isometrically
embedded norming subspace without increasing the optimal projection bound. -/
theorem lawNorm_le_enorm_truncation_mul_of_norming (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) ν μ)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) (x : ι → X) :
    ν.lawNorm p x ≤ ‖h.truncation X Finset.univ‖ₑ *
      ⨆ (y : ι → Y) (_ : (ν.map star).lawNorm p.conjExponent y ≤ 1), ‖∑ i, J (y i) (x i)‖ₑ := by
  have := hi.isProbabilityMeasure
  have hle := h.jointSumNorm_le_mul_jointDualNorm_of_norming J hJ
    (h.jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry J) x
  have h₁ := hi.jointSumNorm_comp_eq_lawNorm Function.injective_id ha p x
  have h₂ := hi.jointSumNorm_conj_comp_eq_lawNorm (X := Y) Function.injective_id ha p.conjExponent
  simp only [id_eq] at h₁ h₂
  simpa only [jointDualNorm_def, h₁, h₂, Function.comp_apply,
    ContinuousLinearMap.flip_apply, LinearIsometry.coe_toContinuousLinearMap] using hle

end TauCeti.BiorthogonalAt
