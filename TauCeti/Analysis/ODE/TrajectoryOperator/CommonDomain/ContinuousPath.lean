/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Fredholm
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Homotopy
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Neg
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.IndexLocalization
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ShiftPath
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# The index of the trajectory operator of a continuous path is its spectral flow

Let `ι : D →L[ℝ] H` be a compact operator from a Banach space into a real Hilbert space, and let
`A` be a continuous path of operators `D → H` which are symmetric through `ι`,
`⟪A s x, ι y⟫ = ⟪ι x, A s y⟫`, each with some invertible shift `c ι - A s`, converging to
invertible operators at `±∞` and differing from the limit at `∞` on every bounded interval by
operators bounded through `ι`. This is how a path of self-adjoint operators with common domain
`range ι` and compact resolvent, such as the asymptotic operators `J₀ ∂ₜ + S(s)` of the Floer
equation with `D = H¹` and `H = L²`, is given by bounded operators. The operator
`D_A u = (ι ∘ u)' + A u` from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`) is then Fredholm
(`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`).

This file proves the index formula of Robbin and Salamon for every such path: if `A s` is
invertible for every `s` outside `(a, b)`, the index of `D_A` is the spectral flow
`TauCeti.domainSpectralFlow ι A a b` of `A` from `a` to `b`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`), so it is the
spectral flow over `[a, b]` for every `a` far enough to the left and every `b` far enough to the
right
(`TauCeti.WeakDerivStep.eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`).
In the convention of `∂ₛ - A`, whose coefficient is `-A`, this is `ind (∂ₛ - A) = -SF(A)`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow`).
No differentiability of `A` and no regularity of its crossings is assumed.

**Proof.** By the localization of the index
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_ae_eq_IccExtend`), and since
the index depends only on the limits
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), the index of `D_A` is the
index `[a, 0; b, 0]` of a *segment family*, where `[μ₁, c₁; μ₂, c₂]` denotes the index of the path
`s ↦ A(μ(s)) - c(s) ι` along the smooth segment from `(μ₁, c₁)` to `(μ₂, c₂)` in the plane of
times and shifts. These indices are

* additive under catenation at invertible operators
  (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_add`);
* zero over `[p, q]` at a shift `c` with `A μ - c ι` invertible for all `μ ∈ [p, q]`
  (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible`);
* between two shifts of one operator, the spectral flow of the shifts
  (`eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow` in the
  namespace `TauCeti.WeakDerivStep`).

On the other side, over `[p, q]` with such a shift `c ≥ 0`, the spectral flow around the rectangle
`(ε, μ) ↦ A μ - ε ι`, `ε ∈ [0, c]`, vanishes
(`TauCeti.domainSpectralFlow_add_domainSpectralFlow_eq_add`) and its top side is invertible.
Admissible shifts exist near every time, within a uniform radius `δ`, so
`[a, 0; μ, c μ] - SF(A; a, μ) - SF(A μ - · ι; 0, c μ)` is unchanged over intervals of length less
than `δ`, hence over `[a, b]` (`TauCeti.apply_eq_of_forall_sub_lt`). Its values at `a` and `b`
give the formula. This is the argument of
`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`, with the spectral
flow of the shifts in place of the Conley–Zehnder indices of the shifted propagators.

## Main results

In the namespace `TauCeti.WeakDerivStep`:

* `index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`: the index of `D_A` is the spectral
  flow of `A` over any interval outside which `A` is invertible.
* `eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`: the index of `D_A` is
  the spectral flow of `A` over `[a, b]` for `a` far enough to the left and `b` far enough to the
  right.
* `index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow`,
  `eventually_index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow`:
  `ind (∂ₛ - A) = -SF(A)`.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, Theorem 4.21.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}

/-! ### Segment families -/

/-- Two shifts `A μ - d ι` and `A ν - d' ι` at times in `[-R, R]` differ by an operator bounded
through `ι`, given a bound through `ι` of `A r - B` for `r ∈ [-R, R]`. -/
private theorem norm_sub_sub_apply_le {B : D →L[ℝ] H} {R c : ℝ}
    (hc : ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) {μ ν : ℝ} (hμ : μ ∈ Icc (-R) R)
    (hν : ν ∈ Icc (-R) R) (d d' : ℝ) (x : D) :
    ‖((A μ - d • ι) - (A ν - d' • ι)) x‖ ≤ (2 * c + |d - d'|) * ‖ι x‖ := by
  have h : ((A μ - d • ι) - (A ν - d' • ι)) x = (A μ - B) x - (A ν - B) x - (d - d') • ι x := by
    simp only [sub_apply, smul_apply, sub_smul]
    abel
  rw [h, add_mul, two_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hc μ hμ x) (hc ν hν x))) ?_)
  rw [norm_smul, Real.norm_eq_abs]

variable (ι A) in
/-- The path of shifted operators `A(μ(s)) - c(s) ι` along the smooth segment
`(μ(s), c(s)) = (μ₁, c₁) + ψ(s) ((μ₂, c₂) - (μ₁, c₁))` of times and shifts, where `ψ` is
`Real.smoothTransition` (`TauCeti.smoothSegmentPath`). It is `A μ₁ - c₁ ι` for `s ≤ 0` and
`A μ₂ - c₂ ι` for `s ≥ 1`. -/
private def segmentFamily (μ₁ c₁ μ₂ c₂ s : ℝ) : D →L[ℝ] H :=
  A (smoothSegmentPath μ₁ μ₂ s) - smoothSegmentPath c₁ c₂ s • ι

private theorem continuous_segmentFamily (hA : Continuous A) (μ₁ c₁ μ₂ c₂ : ℝ) :
    Continuous (segmentFamily ι A μ₁ c₁ μ₂ c₂) :=
  (hA.comp (continuous_smoothSegmentPath μ₁ μ₂)).sub
    ((continuous_smoothSegmentPath c₁ c₂).smul continuous_const)

private theorem tendsto_segmentFamily_atBot (μ₁ c₁ μ₂ c₂ : ℝ) :
    Tendsto (segmentFamily ι A μ₁ c₁ μ₂ c₂) atBot (𝓝 (A μ₁ - c₁ • ι)) :=
  tendsto_const_nhds.congr' <| ((eventuallyEq_smoothSegmentPath_atBot μ₁ μ₂).and
    (eventuallyEq_smoothSegmentPath_atBot c₁ c₂)).mono fun s hs ↦ by
      rw [segmentFamily, hs.1, hs.2]

private theorem tendsto_segmentFamily_atTop (μ₁ c₁ μ₂ c₂ : ℝ) :
    Tendsto (segmentFamily ι A μ₁ c₁ μ₂ c₂) atTop (𝓝 (A μ₂ - c₂ • ι)) :=
  tendsto_const_nhds.congr' <| ((eventuallyEq_smoothSegmentPath_atTop μ₁ μ₂).and
    (eventuallyEq_smoothSegmentPath_atTop c₁ c₂)).mono fun s hs ↦ by
      rw [segmentFamily, hs.1, hs.2]

private theorem memLp_segmentFamily (hA : Continuous A) (μ₁ c₁ μ₂ c₂ : ℝ) :
    MemLp (segmentFamily ι A μ₁ c₁ μ₂ c₂) ∞ μ₀ :=
  (continuous_segmentFamily hA μ₁ c₁ μ₂ c₂).memLp_top_of_tendsto
    (tendsto_segmentFamily_atBot μ₁ c₁ μ₂ c₂) (tendsto_segmentFamily_atTop μ₁ c₁ μ₂ c₂) μ₀

/-- Along a segment family, the difference from its limit at `∞` is bounded through `ι`,
uniformly in `s`. -/
private theorem exists_forall_norm_segmentFamily_sub_apply_le {B : D →L[ℝ] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) (μ₁ c₁ μ₂ c₂ : ℝ) :
    ∃ C, ∀ s x, ‖(segmentFamily ι A μ₁ c₁ μ₂ c₂ s - (A μ₂ - c₂ • ι)) x‖ ≤ C * ‖ι x‖ := by
  obtain ⟨c, hc⟩ := hb (max |μ₁| |μ₂|)
  refine ⟨2 * c + |c₁ - c₂|, fun s x ↦ ?_⟩
  have hμ := segment_eq_uIcc μ₁ μ₂ ▸ smoothSegmentPath_mem_segment μ₁ μ₂ s
  have hc' := segment_eq_uIcc c₁ c₂ ▸ smoothSegmentPath_mem_segment c₁ c₂ s
  have hsub := uIcc_subset_Icc (abs_le.1 (le_max_left |μ₁| |μ₂|)) (abs_le.1 (le_max_right _ _))
  rw [segmentFamily]
  refine (norm_sub_sub_apply_le hc (hsub hμ) (hsub right_mem_uIcc) _ _ x).trans ?_
  have hcs : |smoothSegmentPath c₁ c₂ s - c₂| ≤ |c₁ - c₂| :=
    abs_sub_left_of_mem_uIcc (uIcc_comm c₁ c₂ ▸ hc')
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The bound of `exists_forall_norm_segmentFamily_sub_apply_le` on bounded windows, almost
everywhere, as the Fredholm theorem takes it. -/
private theorem ae_norm_segmentFamily_sub_apply_le {B : D →L[ℝ] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) (μ₁ c₁ μ₂ c₂ T : ℝ) :
    ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x,
      ‖(segmentFamily ι A μ₁ c₁ μ₂ c₂ s - (A μ₂ - c₂ • ι)) x‖ ≤ C * ‖ι x‖ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_segmentFamily_sub_apply_le hb μ₁ c₁ μ₂ c₂
  exact ⟨C, ae_of_all _ fun s _ x ↦ hC s x⟩

variable [CompleteSpace D] [CompleteSpace H]

variable (ι) in
/-- The index `[μ₁, c₁; μ₂, c₂]` of the trajectory operator of the segment family. -/
private def segmentIndex (hA : Continuous A) (μ₁ c₁ μ₂ c₂ : ℝ) : ℤ :=
  (familyDomainTrajectoryOperator (p := 2) ι
    ((memLp_segmentFamily (ι := ι) hA μ₁ c₁ μ₂ c₂).toLp _)).index

/-- **Catenation of segment families.** If the shifts `A a₀ - c₀ ι`, `A a₁ - c₁ ι` and
`A a₂ - c₂ ι` are invertible, `[a₀, c₀; a₂, c₂] = [a₀, c₀; a₁, c₁] + [a₁, c₁; a₂, c₂]`. -/
private theorem segmentIndex_add_segmentIndex (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) {B : D →L[ℝ] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖)
    {a₀ c₀ a₁ c₁ a₂ c₂ : ℝ} (h₀ : (A a₀ - c₀ • ι).IsInvertible)
    (h₁ : (A a₁ - c₁ • ι).IsInvertible) (h₂ : (A a₂ - c₂ • ι).IsInvertible) :
    segmentIndex ι hA a₀ c₀ a₁ c₁ + segmentIndex ι hA a₁ c₁ a₂ c₂ =
      segmentIndex ι hA a₀ c₀ a₂ c₂ := by
  obtain ⟨c, hc⟩ := hb (max |a₁| |a₂|)
  exact (index_familyDomainTrajectoryOperator_eq_add hι
    (inner_sub_smul_apply_comm (hSymm a₀) c₀) h₀ (inner_sub_smul_apply_comm (hSymm a₁) c₁) h₁
    (inner_sub_smul_apply_comm (hSymm a₂) c₂) h₂
    ⟨_, norm_sub_sub_apply_le hc (abs_le.1 (le_max_left _ _)) (abs_le.1 (le_max_right _ _)) c₁ c₂⟩
    (memLp_segmentFamily hA a₀ c₀ a₁ c₁).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) (ae_norm_segmentFamily_sub_apply_le hb a₀ c₀ a₁ c₁)
    (memLp_segmentFamily hA a₁ c₁ a₂ c₂).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) (ae_norm_segmentFamily_sub_apply_le hb a₁ c₁ a₂ c₂)
    (memLp_segmentFamily hA a₀ c₀ a₂ c₂).coeFn_toLp (tendsto_segmentFamily_atBot _ _ _ _)
    (tendsto_segmentFamily_atTop _ _ _ _) (ae_norm_segmentFamily_sub_apply_le hb a₀ c₀ a₂ c₂)).symm

/-- **Invertible pieces.** If `A μ - c ι` is invertible for every `μ ∈ [p, q]`, then
`[p, c; q, c] = 0`. -/
private theorem segmentIndex_eq_zero (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) {B : D →L[ℝ] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) {p q c : ℝ} (hpq : p ≤ q)
    (hinv : ∀ μ ∈ Icc p q, (A μ - c • ι).IsInvertible) : segmentIndex ι hA p c q c = 0 := by
  have hseg (s : ℝ) : segmentFamily ι A p c q c s = A (smoothSegmentPath p q s) - c • ι := by
    rw [segmentFamily, smoothSegmentPath_self]
  refine index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible hι
    (continuous_segmentFamily hA p c q c) (fun s ↦ ?_) (fun s ↦ ?_) (hinv p ⟨le_rfl, hpq⟩)
    (hinv q ⟨hpq, le_rfl⟩) (memLp_segmentFamily hA p c q c).coeFn_toLp
    (tendsto_segmentFamily_atBot _ _ _ _) (tendsto_segmentFamily_atTop _ _ _ _)
    (ae_norm_segmentFamily_sub_apply_le hb p c q c)
  all_goals rw [hseg]
  · exact inner_sub_smul_apply_comm (hSymm _) c
  · exact hinv _ (segment_eq_Icc hpq ▸ smoothSegmentPath_mem_segment p q s)

/-- **Shift pieces.** Between two invertible shifts `A μ - c₁ ι` and `A μ - c₂ ι` with
`c₁, c₂ ≥ 0`, the index `[μ, c₁; μ, c₂]` is the difference of the spectral flows of the shifts
`ε ↦ A μ - ε ι` from `0` to `c₂` and from `0` to `c₁`. -/
private theorem segmentIndex_eq_sub (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ) {μ c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (h₁ : (A μ - c₁ • ι).IsInvertible) (h₂ : (A μ - c₂ • ι).IsInvertible) :
    segmentIndex ι hA μ c₁ μ c₂ =
      domainSpectralFlow ι (fun ε ↦ A μ - ε • ι) 0 c₂ -
        domainSpectralFlow ι (fun ε ↦ A μ - ε • ι) 0 c₁ := by
  have hcont : Continuous fun ε : ℝ ↦ A μ - ε • ι := by fun_prop
  have hsymm (s : Set ℝ) : ∀ ε ∈ s, ∀ x y, ⟪(A μ - ε • ι) x, ι y⟫_ℝ = ⟪ι x, (A μ - ε • ι) y⟫_ℝ :=
    fun ε _ ↦ inner_sub_smul_apply_comm (hSymm μ) ε
  have h₀ (s : Set ℝ) : ∀ ε ∈ s, ∃ c₀ : ℝ, (c₀ • ι - (A μ - ε • ι)).IsInvertible :=
    fun ε _ ↦ exists_isInvertible_smul_sub_sub_smul h₁ ε
  -- Over a long interval `[a, b]`, the index is the spectral flow of the reparametrized shifts.
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := (((eventually_le_atBot 0).prod_mk
    (eventually_ge_atTop 1)).and
    (eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow hι (hSymm μ)
      (continuous_smoothSegmentPath c₁ c₂) (tendsto_smoothSegmentPath_atBot c₁ c₂)
      (tendsto_smoothSegmentPath_atTop c₁ c₂) h₁ h₂ _
      ((memLp_segmentFamily hA μ c₁ μ c₂).coeFn_toLp.mono fun s hs ↦ by
        rw [hs, segmentFamily, smoothSegmentPath_self]))).exists
  have hmaps : MapsTo (smoothSegmentPath c₁ c₂) (Icc a b) (uIcc c₁ c₂) :=
    fun s _ ↦ segment_eq_uIcc c₁ c₂ ▸ smoothSegmentPath_mem_segment c₁ c₂ s
  have hφa : smoothSegmentPath c₁ c₂ a = c₁ := smoothSegmentPath_of_nonpos c₁ c₂ ha
  have hφb : smoothSegmentPath c₁ c₂ b = c₂ := smoothSegmentPath_of_one_le c₁ c₂ hb
  have hab' : a ≤ b := by linarith
  unfold segmentIndex
  rw [hab]
  -- Undo the reparametrization, and split the spectral flow of the shifts from `0` at the smaller
  -- of `c₁` and `c₂`.
  rcases le_total c₁ c₂ with h | h
  · have key := domainSpectralFlow_comp_of_mapsTo hι hab'
      (continuous_smoothSegmentPath c₁ c₂).continuousOn hmaps (by rw [hφa, hφb]; exact h)
      hcont.continuousOn (hsymm _) (h₀ _)
    rw [hφa, hφb] at key
    rw [domainSpectralFlow_add_adjacent_intervals hι hc₁ h hcont.continuousOn (hsymm _) (h₀ _)]
    exact key.trans (by ring)
  · have key := domainSpectralFlow_comp_of_mapsTo_of_ge hι hab'
      (continuous_smoothSegmentPath c₁ c₂).continuousOn hmaps (by rw [hφa, hφb]; exact h)
      hcont.continuousOn (hsymm _) (h₀ _)
    rw [hφa, hφb] at key
    rw [domainSpectralFlow_add_adjacent_intervals hι hc₂ h hcont.continuousOn (hsymm _) (h₀ _)]
    exact key.trans (by ring)

/-! ### Short intervals -/

/-- **The spectral flow over a short interval.** If `A μ - c ι` is invertible for every
`μ ∈ [p, q]`, with `c ≥ 0`, the spectral flow of `A` over `[p, q]` is the spectral flow of the
shifts of `A p` from `0` to `c` minus that of `A q`: the spectral flow around the rectangle
`(ε, μ) ↦ A μ - ε ι` vanishes, and its side at `ε = c` has none. -/
private theorem domainSpectralFlow_eq_sub_of_forall_isInvertible (hι : IsCompactOperator ι)
    (hA : Continuous A) (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {p q c : ℝ} (hpq : p ≤ q) (hc : 0 ≤ c)
    (hinv : ∀ μ ∈ Icc p q, (A μ - c • ι).IsInvertible) :
    domainSpectralFlow ι A p q =
      domainSpectralFlow ι (fun ε ↦ A p - ε • ι) 0 c -
        domainSpectralFlow ι (fun ε ↦ A q - ε • ι) 0 c := by
  have hrect := domainSpectralFlow_add_domainSpectralFlow_eq_add hι
    (G := fun ε μ ↦ A μ - ε • ι) hpq hc (by fun_prop)
    (fun ε _ μ _ ↦ inner_sub_smul_apply_comm (hSymm μ) ε)
    (fun ε _ μ _ ↦ let ⟨_, hc₀⟩ := h₀ μ
      exists_isInvertible_smul_sub_sub_smul (ContinuousLinearMap.isInvertible_sub_comm.1 hc₀) ε)
  have h0 : domainSpectralFlow ι (fun μ ↦ A μ - (0 : ℝ) • ι) p q = domainSpectralFlow ι A p q :=
    domainSpectralFlow_congr fun μ _ ↦ by simp
  beta_reduce at hrect
  rw [h0, domainSpectralFlow_eq_zero_of_forall_isInvertible hι hpq (by fun_prop)
    (fun μ _ ↦ inner_sub_smul_apply_comm (hSymm μ) c) hinv, add_zero] at hrect
  omega

/-- **The step over a short interval.** Let `p ≤ q` with `A μ - c ι` invertible for every
`μ ∈ [p, q]` and some `c ≥ 0`, and `A q - c' ι` invertible for some `c' ≥ 0`. Then
`[a, 0; μ, cμ] - SF(A; a, μ) - SF(A μ - · ι; 0, cμ)` takes the same value at `(μ, cμ) = (p, c)`
and at `(μ, cμ) = (q, c')`. -/
private theorem segmentIndex_sub_sub_eq (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {B : D →L[ℝ] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) {a p q c c' : ℝ}
    (hap : a ≤ p) (hpq : p ≤ q) (ha : (A a).IsInvertible) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hinv : ∀ μ ∈ Icc p q, (A μ - c • ι).IsInvertible) (hq : (A q - c' • ι).IsInvertible) :
    segmentIndex ι hA a 0 q c' - domainSpectralFlow ι A a q -
        domainSpectralFlow ι (fun ε ↦ A q - ε • ι) 0 c' =
      segmentIndex ι hA a 0 p c - domainSpectralFlow ι A a p -
        domainSpectralFlow ι (fun ε ↦ A p - ε • ι) 0 c := by
  have ha₀ : (A a - (0 : ℝ) • ι).IsInvertible := by simpa using ha
  have hp := hinv p ⟨le_rfl, hpq⟩
  have hqc := hinv q ⟨hpq, le_rfl⟩
  -- From `A a` to `A q - c' ι` through `A p - c ι` and `A q - c ι`.
  have h₁ := segmentIndex_add_segmentIndex hι hA hSymm hb ha₀ hp hq
  have h₂ := segmentIndex_add_segmentIndex hι hA hSymm hb hp hqc hq
  have h₃ := segmentIndex_eq_zero hι hA hSymm hb hpq hinv
  have h₄ := segmentIndex_eq_sub hι hA hSymm hc hc' hqc hq
  have hcat := domainSpectralFlow_add_adjacent_intervals hι hap hpq hA.continuousOn
    (fun μ _ ↦ hSymm μ) fun μ _ ↦ h₀ μ
  have hshort := domainSpectralFlow_eq_sub_of_forall_isInvertible hι hA hSymm h₀ hpq hc hinv
  omega

/-! ### The index formula -/

/-- **The index of a segment family is the spectral flow.** If `A a` and `A b` are invertible,
with `a ≤ b`, the index `[a, 0; b, 0]` is the spectral flow of `A` from `a` to `b`. -/
private theorem segmentIndex_eq_domainSpectralFlow (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {B : D →L[ℝ] H}
    (hb : ∀ R, ∃ c, ∀ r ∈ Icc (-R) R, ∀ x, ‖(A r - B) x‖ ≤ c * ‖ι x‖) {a b : ℝ} (hab : a ≤ b)
    (ha : (A a).IsInvertible) (hb' : (A b).IsInvertible) :
    segmentIndex ι hA a 0 b 0 = domainSpectralFlow ι A a b := by
  -- Shifts in `(0, 1)` admissible within a uniform radius `δ` of every time of `[a, b]`.
  obtain ⟨δ, hδ, hloc⟩ :=
    ContinuousLinearMap.exists_pos_forall_exists_mem_Ioo_isInvertible_ofReal_smul_sub hι
      isCompact_Icc hA.continuousOn (fun μ (_ : μ ∈ Icc a b) ↦ h₀ μ) (p := 0) (q := 1) zero_lt_one
  choose! c hc hinv using hloc
  have hadm {p : ℝ} (hp : p ∈ Icc a b) {μ : ℝ} (hμ : μ ∈ Icc a b) (hμp : dist μ p < δ) :
      (A μ - c p • ι).IsInvertible :=
    ContinuousLinearMap.isInvertible_sub_comm.1 (by simpa using hinv p hp μ hμ hμp)
  have hself {μ : ℝ} (hμ : μ ∈ Icc a b) := hadm hμ hμ (by simpa using hδ)
  have ha₀ : (A a - (0 : ℝ) • ι).IsInvertible := by simpa using ha
  have hb₀ : (A b - (0 : ℝ) • ι).IsInvertible := by simpa using hb'
  have hA' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hB' : b ∈ Icc a b := ⟨hab, le_rfl⟩
  -- `[a, 0; μ, c μ] - SF(A; a, μ) - SF(A μ - · ι; 0, c μ)` is unchanged over short intervals.
  have key := apply_eq_of_forall_sub_lt (f := fun μ ↦ segmentIndex ι hA a 0 μ (c μ) -
      domainSpectralFlow ι A a μ - domainSpectralFlow ι (fun ε ↦ A μ - ε • ι) 0 (c μ)) hab hδ
    fun p q hap hpq hqb hlt ↦ by
      have hp : p ∈ Icc a b := ⟨hap, hpq.trans hqb⟩
      have hq : q ∈ Icc a b := ⟨hap.trans hpq, hqb⟩
      -- The shift `c p` is admissible along `[p, q]`.
      refine (segmentIndex_sub_sub_eq hι hA hSymm h₀ hb hap hpq ha (hc p hp).1.le (hc q hq).1.le
        (fun μ hμ ↦ hadm hp (Icc_subset_Icc hap hqb hμ) ?_) (hself hq)).symm
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hμ.1])]
      linarith [hμ.2]
  -- At the invertible ends the shifts start at an invertible shift.
  have hend := segmentIndex_eq_sub hι hA hSymm le_rfl (hc a hA').1.le ha₀ (hself hA')
  have hend' := segmentIndex_eq_sub hι hA hSymm (hc b hB').1.le le_rfl (hself hB') hb₀
  have hcat := segmentIndex_add_segmentIndex hι hA hSymm hb ha₀ (hself hB') hb₀
  simp only [domainSpectralFlow_self] at key hend hend'
  omega

omit [CompleteSpace H] in
/-- A path converging to invertible operators at `±∞` is invertible outside `(a, b)` for every
`a` far enough to the left and every `b` far enough to the right. -/
private theorem eventually_le_and_forall_notMem_Ioo_isInvertible {Bbot Btop : D →L[ℝ] H}
    (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop)) :
    ∀ᶠ ab in atBot ×ˢ atTop, ab.1 ≤ ab.2 ∧ ∀ s ∉ Ioo ab.1 ab.2, (A s).IsInvertible := by
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.1 (hbot.eventually hBbot.eventually_nhds)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (htop.eventually hBtop.eventually_nhds)
  filter_upwards [(eventually_le_atBot (min a₀ b₀)).prod_mk (eventually_ge_atTop (max a₀ b₀))]
    with ⟨a, b⟩ ⟨ha, hb⟩
  refine ⟨ha.trans ((min_le_right _ _).trans ((le_max_right _ _).trans hb)), fun s hs ↦ ?_⟩
  rcases not_and_or.1 hs with h | h
  · exact ha₀ s ((not_lt.1 h).trans (ha.trans (min_le_left _ _)))
  · exact hb₀ s ((le_max_right _ _).trans (hb.trans (not_lt.1 h)))

/-- **The index is the spectral flow.** Let `ι : D → H` be a compact operator from a Banach space
into a real Hilbert space, and `A` a continuous path of operators `D → H`, each symmetric through
`ι` and with some invertible shift `c ι - A s`, converging to invertible operators `Bbot` at `-∞`
and `Btop` at `∞`, and differing from `Btop` on every bounded interval by operators bounded through
`ι`. If `A s` is invertible for every `s` outside `(a, b)`, then the index of
`u ↦ (ι ∘ u)' + A u` from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)` is the spectral flow of `A`
from `a` to `b`. -/
theorem index_familyDomainTrajectoryOperator_eq_domainSpectralFlow (hι : IsCompactOperator ι)
    (hA : Continuous A) (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {Bbot Btop : D →L[ℝ] H}
    (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible) {AL : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 Bbot)) (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖)
    {a b : ℝ} (hab : a ≤ b) (hInv : ∀ s ∉ Ioo a b, (A s).IsInvertible) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = domainSpectralFlow ι A a b := by
  have hb := forall_norm_sub_apply_le hA hc
  have ha : (A a).IsInvertible := hInv a fun h ↦ lt_irrefl a h.1
  have hb' : (A b).IsInvertible := hInv b fun h ↦ lt_irrefl b h.2
  -- The path stopped at `a` and at `b`, `Set.IccExtend` of `A` on `[a, b]`.
  have hE : Continuous fun s ↦ A (max a (min b s)) := by fun_prop
  have hEbot : Tendsto (fun s ↦ A (max a (min b s))) atBot (𝓝 (A a)) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun s hs ↦ by
      simp only [min_eq_right (hs.trans hab), max_eq_left hs])
  have hEtop : Tendsto (fun s ↦ A (max a (min b s))) atTop (𝓝 (A b)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop b).mono fun s hs ↦ by
      simp only [min_eq_left hs, max_eq_right hab])
  have hEm := hE.memLp_top_of_tendsto hEbot hEtop μ₀
  -- The stopped path differs from `A b` by operators bounded through `ι`.
  have hEc := ae_norm_comp_sub_apply_le hb (exists_norm_sub_apply_le hb b)
    (φ := fun s ↦ max a (min b s)) (by fun_prop)
  -- Localize the index to `[a, b]`, then pass to the segment family with the same limits.
  rw [index_familyDomainTrajectoryOperator_eq_of_ae_eq_IccExtend hι hA hSymm hab hInv hBbot hBtop
      hAL hbot htop hc (AL' := hEm.toLp _) (hEm.coeFn_toLp.trans (.of_eq (funext fun s ↦ by
        rw [IccExtend_apply, domRestrict_apply]))),
    index_familyDomainTrajectoryOperator_eq hι (by simpa using hSymm a) ha (by simpa using hSymm b)
      hb' hEm.coeFn_toLp hEbot hEtop hEc (memLp_segmentFamily hA a 0 b 0).coeFn_toLp
      (by simpa using tendsto_segmentFamily_atBot (ι := ι) (A := A) a 0 b 0)
      (by simpa using tendsto_segmentFamily_atTop (ι := ι) (A := A) a 0 b 0)
      (by simpa using ae_norm_segmentFamily_sub_apply_le hb a 0 b 0)]
  exact segmentIndex_eq_domainSpectralFlow hι hA hSymm h₀ hb hab ha hb'

/-- **The index is the spectral flow, eventually.** Under the hypotheses of
`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`, without a
choice of interval, the index of `u ↦ (ι ∘ u)' + A u` is the spectral flow of `A` from `a` to `b`
for every `a` far enough to the left and every `b` far enough to the right. -/
theorem eventually_index_familyDomainTrajectoryOperator_eq_domainSpectralFlow
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {Bbot Btop : D →L[ℝ] H}
    (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible) {AL : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 Bbot)) (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (familyDomainTrajectoryOperator (p := 2) ι AL).index = domainSpectralFlow ι A ab.1 ab.2 := by
  filter_upwards [eventually_le_and_forall_notMem_Ioo_isInvertible hBbot hBtop hbot htop]
    with ab ⟨hab, hInv⟩
  exact index_familyDomainTrajectoryOperator_eq_domainSpectralFlow hι hA hSymm h₀ hBbot hBtop hAL
    hbot htop hc hab hInv

/-- **The index of `∂ₛ - A` is minus the spectral flow of `A`.** Under the hypotheses of
`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_domainSpectralFlow`, if `A s` is
invertible for every `s` outside `(a, b)`, the index of `u ↦ (ι ∘ u)' - A u`, whose coefficient is
`-A`, is minus the spectral flow of `A` from `a` to `b`. -/
theorem index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {Bbot Btop : D →L[ℝ] H}
    (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible) {AL : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ -A s) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖)
    {a b : ℝ} (hab : a ≤ b) (hInv : ∀ s ∉ Ioo a b, (A s).IsInvertible) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = -domainSpectralFlow ι A a b := by
  have hc' (T : ℝ) : ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x,
      ‖(-A s - -Btop) x‖ ≤ c * ‖ι x‖ := by
    obtain ⟨c, hc⟩ := hc T
    exact ⟨c, hc.mono fun s hs hsT x ↦ by
      rw [neg_sub_neg, ← norm_neg, ← neg_apply, neg_sub]
      exact hs hsT x⟩
  rw [index_familyDomainTrajectoryOperator_eq_domainSpectralFlow (A := fun s ↦ -A s) hι hA.neg
      (fun s x y ↦ by simp [inner_neg_left, inner_neg_right, hSymm s x y])
      (fun s ↦ let ⟨c₀, hc₀⟩ := h₀ s
        ⟨-c₀, ContinuousLinearMap.isInvertible_smul_sub_neg_iff.2 (by rwa [neg_neg])⟩)
      (ContinuousLinearMap.isInvertible_neg_iff.2 hBbot)
      (ContinuousLinearMap.isInvertible_neg_iff.2 hBtop) hAL hbot.neg htop.neg hc' hab
      fun s hs ↦ ContinuousLinearMap.isInvertible_neg_iff.2 (hInv s hs),
    domainSpectralFlow_neg_of_ker_eq_bot hι hab hA.continuousOn (fun s _ ↦ hSymm s)
      (fun s _ ↦ h₀ s) (LinearMap.ker_eq_bot.2 (hInv a fun h ↦ lt_irrefl a h.1).injective)
      (LinearMap.ker_eq_bot.2 (hInv b fun h ↦ lt_irrefl b h.2).injective)]

/-- **The index of `∂ₛ - A` is minus the spectral flow of `A`, eventually.** Under the hypotheses
of `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow`,
without a choice of interval, the index of `u ↦ (ι ∘ u)' - A u` is minus the spectral flow of `A`
from `a` to `b` for every `a` far enough to the left and every `b` far enough to the right. -/
theorem eventually_index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow
    (hι : IsCompactOperator ι) (hA : Continuous A)
    (hSymm : ∀ s x y, ⟪A s x, ι y⟫_ℝ = ⟪ι x, A s y⟫_ℝ)
    (h₀ : ∀ s, ∃ c₀ : ℝ, (c₀ • ι - A s).IsInvertible) {Bbot Btop : D →L[ℝ] H}
    (hBbot : Bbot.IsInvertible) (hBtop : Btop.IsInvertible) {AL : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ -A s) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ c * ‖ι x‖) :
    ∀ᶠ ab in atBot ×ˢ atTop,
      (familyDomainTrajectoryOperator (p := 2) ι AL).index = -domainSpectralFlow ι A ab.1 ab.2 := by
  filter_upwards [eventually_le_and_forall_notMem_Ioo_isInvertible hBbot hBtop hbot htop]
    with ab ⟨hab, hInv⟩
  exact index_familyDomainTrajectoryOperator_neg_eq_neg_domainSpectralFlow hι hA hSymm h₀ hBbot
    hBtop hAL hbot htop hc hab hInv

end TauCeti.WeakDerivStep
