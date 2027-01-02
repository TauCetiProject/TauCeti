/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Basic
public import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.Data.ENNReal.Operations
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Projection norms on norming subspaces

For a biorthogonal system `(a, b)`, let `J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X` have norming range.
Equivalently, evaluation embeds `X` isometrically in the dual of `Y`
(`ContinuousLinearMap.isometry_flip_iff_norming`). Assume the measure is semifinite at
`p = 1` and `p = ∞`.

* `TauCeti.BiorthogonalAt.enorm_truncation_le_iff_of_norming` and
  `TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup_of_norming` identify the truncation norm
  on `X` with the optimal coefficient bound on `Y` for the conjugated tests at exponent `p'`.
* `TauCeti.BiorthogonalAt.jointSumNorm_le_enorm_truncation_mul_of_norming` bounds the
  coefficient norm on `X` by this constant times the dual test restricted to `Y`.

When the coordinates are their own biorthogonal tests and those in the finite set `t` are
independent with a common law, `TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup_lawNorm_of_norming`
and `TauCeti.BiorthogonalAt.lawNorm_le_enorm_truncation_mul_of_norming` express these results
in terms of that law and its conjugate, as in
`TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup_lawNorm`.

The coefficient formula makes sense even for incomplete `Y`. The proof uses
`TauCeti.jointSumNorm_le_of_forall_enorm_sum_apply_le` to test against simple functions
and `ENNReal.eq_iSup_div_of_le_iff` to recover the supremum of ratios, as in
`TauCeti.BiorthogonalAt.enorm_truncation_eq_iSup`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 109–113.
-/

public section

open MeasureTheory ProbabilityTheory NormedSpace
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι κ 𝕜 X Y : Type*} [MeasurableSpace Ω] [Fintype κ] [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜} {t : Finset ι}

/-- For an isometric embedding `J : Y → X⋆`, the `L^{p'}` norm of `∑ k, conj (b (e k)) • y k`
is at most the truncation norm on `Lᵖ(μ; X)` times the joint dual norm of the canonical image
of `y` in `Y⋆⋆`. This dual norm tests against all of `Y⋆`, and `Y` need not norm `X`.
At `p = 1` the measure is assumed semifinite. -/
theorem jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry
    (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hμ : p ≠ 1 ∨ ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (y : κ → Y) :
    jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ y ≤
      ‖h.truncation X t‖ₑ * jointDualNorm (fun k ↦ a (e k)) p μ
        (fun k ↦ inclusionInDoubleDual 𝕜 Y (y k)) := by
  have he : jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ (J ∘ y) =
      jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ y := by
    simp only [jointSumNorm_def, Function.comp_apply, ← map_smul, ← map_sum]
    exact J.eLpNorm_comp _ _ _
  rw [← he]
  refine (h.jointSumNorm_conj_le_enorm_truncation_mul_jointDualNorm_of_equiv e hμ
    (J ∘ y)).trans (mul_le_mul' le_rfl ?_)
  have hcomp : J ∘ y = fun k ↦ (inclusionInDoubleDual 𝕜 Y (y k)).comp
      J.toContinuousLinearMap.flip := by ext k x; simp
  rw [hcomp]
  refine (J.toContinuousLinearMap.flip.jointDualNorm_comp_le _).trans
    (mul_le_of_le_one_left' ?_)
  rw [ContinuousLinearMap.opENorm_flip, ← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 J.norm_toContinuousLinearMap_le

/-- **Projection bounds on a norming subspace.** The norm of the finite projection on `X`
is at most `K` exactly when the conjugated coefficient sums on `Y` satisfy the dual test with
constant `K`. Evaluation is assumed isometric from `X` to `Y⋆`, and the measure semifinite
at the endpoints. -/
theorem enorm_truncation_le_iff_of_norming (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) {K : ℝ≥0∞} :
    ‖h.truncation X t‖ₑ ≤ K ↔
      ∀ y : κ → Y, jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ y ≤
        K * jointDualNorm (fun k ↦ a (e k)) p μ (fun k ↦ inclusionInDoubleDual 𝕜 Y (y k)) := by
  constructor
  · intro hK y
    exact (h.jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry e
      (hμ.imp_left And.left) J y).trans (mul_le_mul' hK le_rfl)
  intro hK
  refine h.enorm_truncation_le_of_forall_jointSumNorm_le e fun x ↦ ?_
  refine ((h.comp_coe_equiv e).jointSumNorm_le_mul_jointDualNorm_of_norming
    (hμ.imp_left And.right) J.toContinuousLinearMap hJ hK x).trans (mul_le_mul' le_rfl ?_)
  have hcomp : J.toContinuousLinearMap.flip ∘ x =
      fun k ↦ (inclusionInDoubleDual 𝕜 X (x k)).comp J.toContinuousLinearMap := by ext k y; simp
  rw [hcomp]
  refine (J.toContinuousLinearMap.jointDualNorm_comp_le _).trans (mul_le_of_le_one_left' ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 J.norm_toContinuousLinearMap_le

/-- **The exact conjugate constant.** The projection norm on `X` equals the best
coefficient bound on any norming subspace of its dual, with coordinates and tests
interchanged and conjugated. At the endpoints the measure is assumed semifinite. -/
theorem enorm_truncation_eq_iSup_of_norming (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) :
    ‖h.truncation X t‖ₑ = ⨆ y : κ → Y,
      jointSumNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ y /
        jointDualNorm (fun k ↦ a (e k)) p μ (fun k ↦ inclusionInDoubleDual 𝕜 Y (y k)) := by
  classical
  refine ENNReal.eq_iSup_div_of_le_iff (fun y ↦ ?_)
    fun _ ↦ h.enorm_truncation_le_iff_of_norming e hμ J hJ
  rw [← (h.comp_coe_equiv e).enorm_finiteDualEquiv_symm]
  exact eNorm_ne_top

/-- The coefficient norm of `x` is at most the truncation norm times the dual test
restricted to the norming image of `J`. At the endpoints the measure is assumed semifinite. -/
theorem jointSumNorm_le_enorm_truncation_mul_of_norming (h : BiorthogonalAt a b p μ) (e : κ ≃ t)
    (hμ : p ≠ 1 ∧ p ≠ ∞ ∨
      ∀ s, MeasurableSet s → μ s ≠ 0 → ∃ u ⊆ s, MeasurableSet u ∧ μ u ≠ 0 ∧ μ u < ∞)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) (x : κ → X) :
    jointSumNorm (fun k ↦ a (e k)) p μ x ≤ ‖h.truncation X t‖ₑ *
      jointDualNorm (fun k ω ↦ conj (b (e k) ω)) p.conjExponent μ
        (J.toContinuousLinearMap.flip ∘ x) :=
  (h.comp_coe_equiv e).jointSumNorm_le_mul_jointDualNorm_of_norming
    (hμ.imp_left And.right) J.toContinuousLinearMap hJ
    (h.jointSumNorm_conj_le_enorm_truncation_mul_of_linearIsometry e (hμ.imp_left And.left) J) x

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- Suppose the coordinates are their own biorthogonal tests at `p` and those in `t` are
independent with common law `ν`. The projection norm on `X` equals the coefficient constant
at law `ν.map star` on `Y` and the conjugate exponent. For symmetric laws the two laws agree. -/
theorem enorm_truncation_eq_iSup_lawNorm_of_norming (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ) (e : κ ≃ t)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) :
    ‖h.truncation X t‖ₑ = ⨆ y : κ → Y, (ν.map star).lawNorm p.conjExponent y /
      ⨆ (z : κ → StrongDual 𝕜 Y) (_ : ν.lawNorm p z ≤ 1), ‖∑ k, z k (y k)‖ₑ := by
  have := hi.isProbabilityMeasure
  rw [h.enorm_truncation_eq_iSup_of_norming e
    (.inr fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top μ s⟩) J hJ]
  simp only [jointDualNorm_def, hi.jointSumNorm_comp_eq_lawNorm e.injective (fun k ↦ ha (e k)),
    hi.jointSumNorm_conj_comp_eq_lawNorm e.injective (fun k ↦ ha (e k)), dual_def]

/-- Suppose the coordinates are their own biorthogonal tests at `p` and those in `t` are
independent with common law `ν`. The dual test can be restricted to any isometrically
embedded norming subspace without increasing the optimal projection bound. -/
theorem lawNorm_le_enorm_truncation_mul_of_norming (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ) (e : κ ≃ t)
    (J : Y →ₗᵢ[𝕜] StrongDual 𝕜 X) (hJ : Isometry J.toContinuousLinearMap.flip) (x : κ → X) :
    ν.lawNorm p x ≤ ‖h.truncation X t‖ₑ *
      ⨆ (y : κ → Y) (_ : (ν.map star).lawNorm p.conjExponent y ≤ 1), ‖∑ k, J (y k) (x k)‖ₑ := by
  have := hi.isProbabilityMeasure
  have hle := h.jointSumNorm_le_enorm_truncation_mul_of_norming e
    (.inr fun s hs h0 ↦ ⟨s, subset_rfl, hs, h0, measure_lt_top μ s⟩) J hJ x
  simpa only [jointDualNorm_def, hi.jointSumNorm_comp_eq_lawNorm e.injective (fun k ↦ ha (e k)),
    hi.jointSumNorm_conj_comp_eq_lawNorm e.injective (fun k ↦ ha (e k)), Function.comp_apply,
    ContinuousLinearMap.flip_apply, LinearIsometry.coe_toContinuousLinearMap] using hle

end TauCeti.BiorthogonalAt
