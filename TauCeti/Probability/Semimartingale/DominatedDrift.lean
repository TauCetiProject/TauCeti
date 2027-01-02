/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.IntegrableSup
public import TauCeti.Probability.Semimartingale.Special
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Probability.Martingale.Local.ScalarTests
import TauCeti.Probability.Process.IntegrableSup.Variation
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.OrthonormalExpansion
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.SupremumProcess
import TauCeti.Probability.Semimartingale.Stability

/-!
# Special semimartingales from a dominated drift in a Hilbert space

Fix a complete filtration on which the measure is σ-finite. Let `X` be a strongly adapted process
with càdlàg paths and values in a Hilbert space `H`, whose coordinates `⟪h, X⟫`, `‖h‖ ≤ 1`, have
compensators, the increments of which are almost surely bounded above by those of one process `B` of
locally integrable variation. Then the compensators of the coordinates in a Hilbert basis of the
closed span of the range of `X` are almost surely the coordinates of one `H`-valued process `A`,
whose increments are almost surely bounded by those of `B`. If the running supremum of `X - X ⊥` is
locally integrable, then `X - X ⊥ - A` is a local martingale, so `X` is a special semimartingale.
The space `H` need not be separable, since the range of `X` is.

No bound on a sum over the basis is needed: the domination of the drift of every unit vector
controls the norm of the drift.

## Main statements

* `Orthonormal.ae_norm_sum_le_of_dominated_compensator`: almost surely, the increments of all the
  partial sums of the compensators of the coordinates are dominated by those of `B`.
* `MeasureTheory.StronglyAdapted.exists_isSemimartingaleDecomposition_of_dominated_compensator`: a
  decomposition of `X` whose finite variation part has increments dominated by those of `B`.
* `MeasureTheory.StronglyAdapted.isSpecialSemimartingale_of_dominated_compensator`: `X` is a special
  semimartingale.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §10.

## Provenance

The construction of the decomposition is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/Decomposition.lean` by Rémy Degenne, declarations
`ae_norm_sum_le_of_dominated` and `IsQuasimartingale.isSemimartingale`: the compensators of the
coordinates in a Hilbert basis are combined into the finite variation part, and the remainder is
checked coordinate by coordinate. There the process is a quasimartingale stopped at a deterministic
time, with values in a separable space, and `B` is predictable, increasing and right-continuous.
Here `X` is any process with locally integrable supremum and such compensators, `B` only has locally
integrable variation, and `H` need not be separable.
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace Orthonormal

variable {ι Ω H w : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [SigmaFiniteFiltration P 𝓕] [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X : ι → Ω → H} {B : ι → Ω → ℝ} {b : w → H} {c : w → ι → Ω → ℝ}

/-- A unit combination of the compensators of the coordinates of `X` in an orthonormal family is the
compensator of the coordinate along a vector of the unit ball, so `B` dominates its increments. -/
private theorem ae_sum_mul_sub_le (hb : Orthonormal ℝ b)
    (hc : ∀ i, IsPredictableCompensator (fun t ω ↦ ⟪b i, X t ω⟫_ℝ) (c i) 𝓕 P)
    (hdom : ∀ h : H, ‖h‖ ≤ 1 → ∀ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P →
        ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C t ω - C s ω ≤ B t ω - B s ω)
    (J : Finset w) (a : w → ℝ) (ha : ∑ i ∈ J, ‖a i‖ ^ 2 ≤ 1) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ∑ i ∈ J, a i * (c i t ω - c i s ω) ≤ B t ω - B s ω := by
  have hv : ‖∑ i ∈ J, a i • b i‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq, hb.inner_sum]
    simpa [sq] using ha
  have hsum := IsPredictableCompensator.finsetSum (s := J) (P := P) (𝓕 := 𝓕)
    fun i _ ↦ (hc i).const_smul (a i)
  have heq : (∑ i ∈ J, a i • fun t ω ↦ ⟪b i, X t ω⟫_ℝ) =
      fun t ω ↦ ⟪∑ i ∈ J, a i • b i, X t ω⟫_ℝ := by
    ext t ω
    simp [sum_inner, real_inner_smul_left]
  rw [heq] at hsum
  filter_upwards [hdom _ hv _ hsum] with ω hω s t hst
  simpa [mul_sub, Finset.sum_sub_distrib] using hω s t hst

/-- **The drifts of the coordinates are dominated in `ℓ²`.** For a filtration on which the measure
is σ-finite, let `b` be a countable orthonormal family and `c i` compensators of the coordinates
`⟪b i, X⟫`. Suppose that the increments of every compensator of every coordinate `⟪h, X⟫`,
`‖h‖ ≤ 1`, are almost surely bounded above by those of `B`. Then almost surely
`‖∑ i ∈ J, (c i t - c i s) • b i‖ ≤ B t - B s` for all finite `J` and all `s ≤ t`. -/
theorem ae_norm_sum_le_of_dominated_compensator [Countable w] (hb : Orthonormal ℝ b)
    (hc : ∀ i, IsPredictableCompensator (fun t ω ↦ ⟪b i, X t ω⟫_ℝ) (c i) 𝓕 P)
    (hdom : ∀ h : H, ‖h‖ ≤ 1 → ∀ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P →
        ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C t ω - C s ω ≤ B t ω - B s ω) :
    ∀ᵐ ω ∂P, ∀ (J : Finset w) (s t : ι), s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • b i‖ ≤ B t ω - B s ω :=
  hb.ae_norm_sum_le_of_dominated fun J a ha ↦ by
    filter_upwards [hb.ae_sum_mul_sub_le hc hdom J a ha,
      hb.ae_sum_mul_sub_le hc hdom J (-a) (by simpa using ha)] with ω h₁ h₂ s t hst
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨neg_le.1 (by simpa using h₂ s t hst), h₁ s t hst⟩

end Orthonormal

namespace MeasureTheory.StronglyAdapted

variable {ι Ω H : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [𝓕.IsComplete P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {X : ι → Ω → H} {B : ι → Ω → ℝ}

omit [𝓕.IsComplete P] in
/-- If the coordinates of `A` in a Hilbert basis are, almost surely, compensators of those of `X`,
then `X - X ⊥ - A` is a local martingale, provided the running supremum of `X - X ⊥` is locally
integrable and `A` has locally integrable variation. -/
private theorem isLocalMartingale_sub_bot_sub (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hXsup : HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P)
    {w : Type*} (e : HilbertBasis w ℝ H) {c : w → ι → Ω → ℝ}
    (hc : ∀ i, IsPredictableCompensator (fun t ω ↦ ⟪e i, X t ω⟫_ℝ) (c i) 𝓕 P)
    {A : ι → Ω → H} (hAa : StronglyAdapted 𝓕 A) (hAv : HasFiniteVariation A)
    (hAint : HasLocallyIntegrableVariation A 𝓕 P)
    (hAc : ∀ᵐ ω ∂P, ∀ t i, ⟪e i, A t ω⟫_ℝ = c i t ω) :
    IsLocalMartingale (X - (fun _ ↦ X ⊥) - A) 𝓕 P := by
  have hAsup : HasLocallyIntegrableSup A 𝓕 P :=
    hAa.hasLocallyIntegrableSup_of_locally_lintegral_eVariationOn_lt_top hAv.isRightContinuous
      (Locally.mono (fun _ h ↦ h.lintegral_eVariationOn_lt_top)
        (hasLocallyIntegrableVariation_def.1 hAint))
  set M : ι → Ω → H := X - (fun _ ↦ X ⊥) - A with hM
  have hMa : StronglyAdapted 𝓕 M :=
    (hX.sub fun _ ↦ hX.stronglyMeasurable_le bot_le).sub hAa
  have hMc (ω : Ω) : IsCadlag (M · ω) := ((hXc ω).sub .const).sub (hAv.isCadlag ω)
  have hMsup : HasLocallyIntegrableSup M 𝓕 P :=
    hXsup.sub hAsup <| .of_prop <| hasStronglyMeasurableSupProcess_iff.2 <|
      hMa.stronglyMeasurable_uncurry_biSup_eNorm_le_of_isRightContinuous
        fun ω ↦ (hMc ω).isRightContinuous
  -- The coordinates of `M` are the local martingales `⟪e i, X⟫ - c i`, started at `0`.
  refine hMa.isLocalMartingale_of_separating_tests hMc hMsup
    (Y := Set.range fun i ↦ innerSL ℝ (e i))
    (fun x hx ↦ e.eq_zero_of_forall_inner_eq_zero fun i ↦
      (real_inner_comm (e i) x).trans (by simpa only [innerSL_apply_apply] using hx _ ⟨i, rfl⟩)) ?_
  rintro _ ⟨i, rfl⟩
  refine (hc i).isLocalMartingale_sub.sub_bot.congr
    (fun t ↦ (innerSL ℝ (e i)).continuous.comp_stronglyMeasurable (hMa t))
    (fun ω ↦ (hMc ω).continuous_comp (innerSL ℝ (e i)).continuous) ?_
  filter_upwards [hAc] with ω hω t
  simp only [hM, Pi.sub_apply, (hc i).bot_eq_zero, sub_zero, innerSL_apply_apply, inner_sub_right,
    hω t i]
  ring

/-- `exists_isSemimartingaleDecomposition_of_dominated_compensator` in a separable space, where
there is a countable Hilbert basis. -/
private theorem exists_isSemimartingaleDecomposition_of_separableSpace [SeparableSpace H]
    (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hXsup : HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P)
    (hBint : HasLocallyIntegrableVariation B 𝓕 P)
    (hcomp : ∀ h : H, ‖h‖ ≤ 1 → ∃ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P)
    (hdom : ∀ h : H, ‖h‖ ≤ 1 → ∀ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P →
        ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C t ω - C s ω ≤ B t ω - B s ω) :
    ∃ M A : ι → Ω → H, IsSemimartingaleDecomposition X M A 𝓕 P ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ‖A t ω - A s ω‖ ≤ B t ω - B s ω := by
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := e.orthonormal.countable_of_separableSpace
  choose c hc using fun i ↦ hcomp (e i) (e.orthonormal.1 i).le
  -- `B` is almost surely increasing, since `0` is a compensator of `⟪0, X⟫`.
  have hB : ∀ᵐ ω ∂P, Monotone (B · ω) := by
    have h0 : IsPredictableCompensator (fun t ω ↦ ⟪(0 : H), X t ω⟫_ℝ) 0 𝓕 P := by
      have : (fun t ω ↦ ⟪(0 : H), X t ω⟫_ℝ) = 0 := by
        ext t ω
        simp
      rw [this]
      exact isLocalMartingale_zero.isPredictableCompensator_zero
    filter_upwards [hdom 0 (by simp) 0 h0] with ω hω s t hst
    simpa using hω s t hst
  obtain ⟨B', hB'B, hB'_mono, hB'_rc, hB'int⟩ := hBint.exists_monotone_ae_eq hB
  have hbound : ∀ᵐ ω ∂P, ∀ (J : Finset w) (s t : ι), s ≤ t →
      ‖∑ i ∈ J, (c i t ω - c i s ω) • e i‖ ≤ B' t ω - B' s ω := by
    filter_upwards [e.orthonormal.ae_norm_sum_le_of_dominated_compensator hc hdom, hB'B]
      with ω h hω J s t hst
    rw [hω, hω]
    exact h J s t hst
  obtain ⟨A, hAa, hA0, hArc, hAbv, hAB, hAc⟩ := e.orthonormal.exists_of_ae_norm_sum_le
    (fun i ↦ (hc i).isStronglyPredictable.stronglyMeasurable_apply)
    (fun i ↦ (hc i).bot_eq_zero) hB'_mono hB'_rc hbound
  have hAv : HasFiniteVariation A := ⟨hArc, hAbv⟩
  have hAint : HasLocallyIntegrableVariation A 𝓕 P := by
    refine hB'int.of_edist_le fun ω s t hst ↦ ?_
    rw [edist_comm, edist_comm (B' s ω), edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((hAB s t ω hst).trans (le_abs_self _))
  refine ⟨X - (fun _ ↦ X ⊥) - A, A,
    ⟨isLocalMartingale_sub_bot_sub hX hXc hXsup e hc hAa hAv hAint hAc, hAa, hAv,
      by simp [hA0], hA0, fun t ω ↦ by simp only [Pi.sub_apply]; abel⟩, hAint, ?_⟩
  filter_upwards [hB'B] with ω hω s t hst
  simpa only [hω] using hAB s t ω hst

/-- For a complete filtration on which the measure is σ-finite, let `X` be a strongly adapted
process with càdlàg paths in a Hilbert space, such that the running supremum of `X - X ⊥` is locally
integrable, and let `B` be a process of locally integrable variation. Suppose that every coordinate
`⟪h, X⟫`, `‖h‖ ≤ 1`, has a compensator, and that the increments of each of its compensators are
almost surely bounded above by those of `B`. Then `X` has a semimartingale decomposition whose
finite variation part has locally integrable variation and, almost surely, increments of norm at
most those of `B`. -/
theorem exists_isSemimartingaleDecomposition_of_dominated_compensator (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hXsup : HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P)
    (hBint : HasLocallyIntegrableVariation B 𝓕 P)
    (hcomp : ∀ h : H, ‖h‖ ≤ 1 → ∃ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P)
    (hdom : ∀ h : H, ‖h‖ ≤ 1 → ∀ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P →
        ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C t ω - C s ω ≤ B t ω - B s ω) :
    ∃ M A : ι → Ω → H, IsSemimartingaleDecomposition X M A 𝓕 P ∧
      HasLocallyIntegrableVariation A 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ‖A t ω - A s ω‖ ≤ B t ω - B s ω := by
  -- `X` takes its values in the separable closed subspace `K` spanned by its range.
  set K : Submodule ℝ H :=
    (Submodule.span ℝ (Set.range (Function.uncurry X))).topologicalClosure
  have hXK (t : ι) (ω : Ω) : X t ω ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(t, ω), rfl⟩)
  have hK : IsSeparable (K : Set H) := by
    rw [Submodule.topologicalClosure_coe]
    exact (hX.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hXc ω).isRightContinuous).stronglyMeasurable_uncurry.isSeparable_range.span.closure
  have : SeparableSpace K := hK.separableSpace
  have : CompleteSpace K :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set Y : ι → Ω → K := fun t ω ↦ K.orthogonalProjectionOnto (X t ω)
  have hY (t : ι) (ω : Ω) : (Y t ω : H) = X t ω := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_eq_self_iff.2 (hXK t ω)
  have hinner (h : K) : (fun t ω ↦ ⟪h, Y t ω⟫_ℝ) = fun t ω ↦ ⟪(h : H), X t ω⟫_ℝ := by
    ext t ω
    rw [Submodule.coe_inner, hY]
  obtain ⟨M, A, hMA, hA, hAB⟩ := exists_isSemimartingaleDecomposition_of_separableSpace
    (X := Y) (B := B) (P := P) (𝓕 := 𝓕)
    (fun t ↦ K.orthogonalProjectionOnto.continuous.comp_stronglyMeasurable (hX t))
    (fun ω ↦ (hXc ω).continuous_comp K.orthogonalProjectionOnto.continuous)
    (hXsup.of_eNorm_eq fun t ω ↦ eNorm_eq_iff_norm_eq.2 <| by
      simp only [Pi.sub_apply, ← Submodule.norm_coe, Submodule.coe_sub, hY])
    hBint (fun h hh ↦ hinner h ▸ hcomp h ((Submodule.norm_coe h).trans_le hh))
    (fun h hh ↦ hinner h ▸ hdom h ((Submodule.norm_coe h).trans_le hh))
  have h := hMA.continuousLinearMap_comp K.subtypeL
  simp only [Submodule.subtypeL_apply, hY] at h
  refine ⟨_, _, h, hA.continuousLinearMap_comp K.subtypeL, ?_⟩
  simpa only [← Submodule.coe_sub, Submodule.norm_coe] using hAB

/-- For a complete filtration on which the measure is σ-finite, a strongly adapted process `X` with
càdlàg paths in a Hilbert space is a special semimartingale if the running supremum of `X - X ⊥` is
locally integrable and the compensators of its coordinates `⟪h, X⟫`, `‖h‖ ≤ 1`, exist and have
increments dominated by those of one process `B` of locally integrable variation. -/
theorem isSpecialSemimartingale_of_dominated_compensator (hX : StronglyAdapted 𝓕 X)
    (hXc : ∀ ω, IsCadlag (X · ω)) (hXsup : HasLocallyIntegrableSup (X - fun _ ↦ X ⊥) 𝓕 P)
    (hBint : HasLocallyIntegrableVariation B 𝓕 P)
    (hcomp : ∀ h : H, ‖h‖ ≤ 1 → ∃ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P)
    (hdom : ∀ h : H, ‖h‖ ≤ 1 → ∀ C : ι → Ω → ℝ,
      IsPredictableCompensator (fun t ω ↦ ⟪h, X t ω⟫_ℝ) C 𝓕 P →
        ∀ᵐ ω ∂P, ∀ s t, s ≤ t → C t ω - C s ω ≤ B t ω - B s ω) :
    IsSpecialSemimartingale X 𝓕 P := by
  obtain ⟨M, A, hMA, hA, -⟩ := hX.exists_isSemimartingaleDecomposition_of_dominated_compensator
    hXc hXsup hBint hcomp hdom
  exact ⟨hX, hXc, M, A, hMA, hA⟩

end MeasureTheory.StronglyAdapted
