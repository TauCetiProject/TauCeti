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
import TauCeti.Probability.Process.OrthonormalExpansion
import TauCeti.Probability.Process.SupremumProcess

/-!
# Special semimartingales from a dominated drift in a Hilbert space

Let `X` be a process with values in a separable Hilbert space `H` whose coordinates `⟪h, X⟫`,
`‖h‖ ≤ 1`, have compensators, the increments of which are bounded above by those of one process
`B` of locally integrable variation. Then the compensators of the coordinates in a Hilbert basis are
the coordinates of one `H`-valued process `A`, whose increments are bounded by those of `B`. If the
running supremum of `X - X ⊥` is locally integrable, then `X - X ⊥ - A` is a local martingale, so
`X` is a special semimartingale.

No bound on a sum over the basis is needed: the domination of the drift of every unit vector
controls the norm of the drift.

## Main statements

* `MeasureTheory.StronglyAdapted.exists_isSemimartingaleDecomposition_of_dominated_compensator`: a
  decomposition of `X` whose finite variation part has increments dominated by those of `B`.
* `MeasureTheory.StronglyAdapted.isSpecialSemimartingale_of_dominated_compensator`: `X` is a special
  semimartingale.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §10.
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.StronglyAdapted

variable {ι Ω H : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [𝓕.IsComplete P] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {X : ι → Ω → H} {B : ι → Ω → ℝ}

omit [MeasurableSpace ι] [BorelSpace ι] [𝓕.IsComplete P] [CompleteSpace H] [SeparableSpace H] in
/-- A unit combination of the compensators of the coordinates of `X` in an orthonormal family is the
compensator of the coordinate along a vector of the unit ball, so `B` dominates its increments. -/
private theorem ae_sum_mul_sub_le {w : Type*} {b : w → H} (hb : Orthonormal ℝ b)
    {c : w → ι → Ω → ℝ}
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

omit [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SigmaFiniteFiltration P 𝓕]
  [𝓕.IsComplete P] in
/-- A real process of locally integrable variation whose paths are almost surely nondecreasing and
right-continuous agrees almost surely, at all times, with one whose paths all are. -/
private theorem exists_monotone_ae_eq
    (hB : ∀ᵐ ω ∂P, Monotone (B · ω) ∧ IsRightContinuous (B · ω))
    (hBint : HasLocallyIntegrableVariation B 𝓕 P) :
    ∃ B' : ι → Ω → ℝ, (∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω) ∧ (∀ ω, Monotone (B' · ω)) ∧
      (∀ ω, IsRightContinuous (B' · ω)) ∧ HasLocallyIntegrableVariation B' 𝓕 P := by
  classical
  set G : Set Ω := {ω | Monotone (B · ω) ∧ IsRightContinuous (B · ω)}
  refine ⟨fun t ↦ G.indicator (B t),
    hB.mono fun ω hω t ↦ Set.indicator_of_mem (show ω ∈ G from hω) _, fun ω ↦ ?_, fun ω ↦ ?_,
    hBint.of_edist_le fun ω s t _ ↦ by by_cases hω : ω ∈ G <;> simp [hω]⟩
  · by_cases hω : ω ∈ G
    · simpa only [Set.indicator_of_mem hω] using hω.1
    · simpa only [Set.indicator_of_notMem hω] using monotone_const
  · by_cases hω : ω ∈ G
    · simpa only [Set.indicator_of_mem hω] using hω.2
    · simpa only [Set.indicator_of_notMem hω] using continuous_const.isRightContinuous

omit [𝓕.IsComplete P] [SeparableSpace H] in
/-- If the coordinates of `A` in a Hilbert basis are, almost surely, compensators of those of `X`,
then
`X - X ⊥ - A` is a local martingale, provided the running supremum of `X - X ⊥` is locally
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
      (real_inner_comm (e i) x).trans (hx _ ⟨i, rfl⟩)) ?_
  rintro _ ⟨i, rfl⟩
  refine (hc i).isLocalMartingale_sub.sub_bot.congr
    (fun t ↦ (innerSL ℝ (e i)).continuous.comp_stronglyMeasurable (hMa t))
    (fun ω ↦ (hMc ω).continuous_comp (innerSL ℝ (e i)).continuous) ?_
  filter_upwards [hAc] with ω hω t
  simp only [hM, Pi.sub_apply, (hc i).bot_eq_zero, sub_zero, innerSL_apply_apply, inner_sub_right,
    hω t i]
  ring

/-- Let `X` be a strongly adapted process with càdlàg paths in a separable Hilbert space, such that
the running supremum of `X - X ⊥` is locally integrable, and let `B` be a process of locally
integrable variation. Suppose that every coordinate `⟪h, X⟫`, `‖h‖ ≤ 1`, has a compensator, and
that the increments of each of its compensators are almost surely bounded above by those of `B`.
Then `X` has a semimartingale decomposition whose finite variation part has locally integrable
variation and, almost surely, increments of norm at most those of `B`. -/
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
  have : SigmaFinite P := .of_trim (𝓕.le ⊥)
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := e.orthonormal.countable_of_separableSpace
  choose c hc using fun i ↦ hcomp (e i) (e.orthonormal.1 i).le
  -- `B` is almost surely increasing, since `0` is a compensator of `⟪0, X⟫`, and right-continuous.
  have hB : ∀ᵐ ω ∂P, Monotone (B · ω) ∧ IsRightContinuous (B · ω) := by
    have h0 : IsPredictableCompensator (fun t ω ↦ ⟪(0 : H), X t ω⟫_ℝ) 0 𝓕 P := by
      have : (fun t ω ↦ ⟪(0 : H), X t ω⟫_ℝ) = 0 := by
        ext t ω
        simp
      rw [this]
      exact isLocalMartingale_zero.isPredictableCompensator_zero
    filter_upwards [hdom 0 (by simp) 0 h0, hBint.ae_isRightContinuous] with ω hω hrc
    exact ⟨fun s t hst ↦ by simpa using hω s t hst, hrc⟩
  obtain ⟨B', hB'B, hB'_mono, hB'_rc, hB'int⟩ := exists_monotone_ae_eq hB hBint
  have hbound := e.orthonormal.ae_norm_sum_le_of_dominated (P := P) (c := c) (B := B')
    fun J a ha ↦ by
      filter_upwards [ae_sum_mul_sub_le e.orthonormal hc hdom J a ha,
        ae_sum_mul_sub_le e.orthonormal hc hdom J (-a) (by simpa using ha), hB'B] with ω h₁ h₂ hω
        s t hst
      rw [hω, hω]
      refine abs_le.2 ⟨neg_le.1 ?_, h₁ s t hst⟩
      simpa using h₂ s t hst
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

/-- A strongly adapted process with càdlàg paths in a separable Hilbert space is a special
semimartingale if the running supremum of `X - X ⊥` is locally integrable and the compensators of
its coordinates `⟪h, X⟫`, `‖h‖ ≤ 1`, exist and have increments dominated by those of one process
`B` of locally integrable variation. -/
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
