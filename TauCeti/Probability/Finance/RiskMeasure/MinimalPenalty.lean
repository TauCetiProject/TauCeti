/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Convex.Subdifferential.Nonempty

/-!
# The minimal penalty and the dual representations of convex and coherent risk measures

For a risk measure `ρ` on positions `X : Ω → ℝ` and a probability measure `Q` on `Ω`, the
*minimal penalty* `minimalPenalty ρ Q` is the supremum, in `EReal`, of the expected losses
`E_Q[-X]` over the acceptable positions `X`. On a finite set of scenarios with the discrete
σ-algebra, every convex risk measure is recovered from it:
`ρ X = max_Q (E_Q[-X] - minimalPenalty ρ Q)`, the maximum over all probability measures being
attained. For a coherent risk measure the penalty only takes the values `0` and `⊤`, and the
representation becomes a maximum of expected losses over a set of probability measures;
conversely, such a maximum is coherent.

## Main definitions

* `TauCeti.Finance.minimalPenalty ρ Q`: the supremum of `E_Q[-X]` over `X ∈ acceptanceSet ρ`,
  in `EReal`; it may be `⊤`.

## Main results

* `TauCeti.Finance.minimalPenalty_le_of_forall_sub_le`: the minimal penalty lies below every
  penalty `a` with `E_Q[-X] - a ≤ ρ X` for all `X`; in particular below every penalty function
  that represents `ρ`.
* `TauCeti.Finance.IsMonetaryRiskMeasure.minimalPenalty_eq_iSup`: for a monetary `ρ`, the minimal
  penalty is the supremum of `E_Q[-X] - ρ X` over all positions `X`, and it is at least `-ρ 0`
  (`IsMonetaryRiskMeasure.neg_map_zero_le_minimalPenalty`), so it is never `⊥`. It is
  nonpositive exactly when `E_Q[-Y] ≤ ρ Y` for every `Y`
  (`IsMonetaryRiskMeasure.minimalPenalty_nonpos_iff`).
* `TauCeti.Finance.IsMonetaryRiskMeasure.exists_probabilityMeasure_eq_integral_neg`: on a finite
  set, a linear functional `ℓ` with `ρ X + ℓ (Y - X) ≤ ρ Y` for all `Y` is `Y ↦ E_Q[-Y]` for some
  probability measure `Q`.
* `TauCeti.Finance.isGreatest_sub_minimalPenalty`: on a finite set, for a convex risk measure
  `ρ` and every position `X`, `ρ X` is the greatest value of `E_Q[-X] - minimalPenalty ρ Q` over
  all probability measures `Q`.
* `TauCeti.Finance.IsCoherentRiskMeasure.minimalPenalty_eq_zero_or_eq_top`: the minimal penalty
  of a coherent risk measure is `0` or `⊤`.
* `TauCeti.Finance.isGreatest_integral_of_isCoherent`: on a finite set, a coherent risk measure
  `ρ` is the maximum of `E_Q[-X]` over the probability measures of nonpositive minimal penalty
  (Artzner, Delbaen, Eber and Heath).
* `TauCeti.Finance.isCoherent_sSup_integral`: conversely, the supremum of `E_Q[-X]` over a
  nonempty set of probability measures is a coherent risk measure.

## Implementation notes

The representation is proved from a continuous linear subgradient of `ρ` at `X`
(`ConvexOn.exists_continuousLinearMap_add_le`, which applies since a monetary risk measure on a
finite set is continuous). Monotonicity makes its coefficients nonpositive and cash invariance
makes them sum to `-1`, so it is `Y ↦ E_Q[-Y]` for a probability measure `Q`, and the subgradient
inequality says that `X` maximises `Y ↦ E_Q[-Y] - ρ Y`, that is, `Q` attains the maximum. No
compactness argument on the probability simplex is needed.

## References

* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, the definition of the minimal penalty and (4.1)–(4.3) and (4.6).
* P. Artzner, F. Delbaen, J.-M. Eber, D. Heath, *Coherent measures of risk*, Math. Finance 9
  (1999), 203–228, Propositions 3.1 and 4.1.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace TauCeti.Finance

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : (Ω → ℝ) → ℝ} {X Y : Ω → ℝ}
  {Q : ProbabilityMeasure Ω}

/-- The **minimal penalty** of `ρ` at a probability measure `Q`: the supremum of the expected
losses `E_Q[-X]` over the acceptable positions `X`, in `EReal`. It is `⊤` when these expected
losses are unbounded, and `⊥` when no position is acceptable. The expected loss is the Bochner
integral, so a non-integrable position contributes `0`; the definition is meant for positions
integrable under `Q`, as on a finite `Ω` with the discrete σ-algebra. -/
noncomputable def minimalPenalty (ρ : (Ω → ℝ) → ℝ) (Q : ProbabilityMeasure Ω) : EReal :=
  ⨆ X ∈ acceptanceSet ρ, ((∫ ω, -X ω ∂(Q : Measure Ω) : ℝ) : EReal)

/-- The expected loss of an acceptable position is at most the minimal penalty. -/
theorem le_minimalPenalty (hY : Y ∈ acceptanceSet ρ) :
    ((∫ ω, -Y ω ∂(Q : Measure Ω) : ℝ) : EReal) ≤ minimalPenalty ρ Q :=
  le_iSup₂ (f := fun Y (_ : Y ∈ acceptanceSet ρ) => ((∫ ω, -Y ω ∂(Q : Measure Ω) : ℝ) : EReal))
    Y hY

/-- The minimal penalty is at most `c` exactly when the expected loss of every acceptable
position is. -/
theorem minimalPenalty_le_iff {c : EReal} :
    minimalPenalty ρ Q ≤ c ↔
      ∀ Y ∈ acceptanceSet ρ, ((∫ ω, -Y ω ∂(Q : Measure Ω) : ℝ) : EReal) ≤ c :=
  iSup₂_le_iff

/-- The minimal penalty is the least penalty: if `E_Q[-X] - a ≤ ρ X` for every position `X`, then
`minimalPenalty ρ Q ≤ a`. In particular, if `ρ X = sup_Q (E_Q[-X] - α Q)` for every `X`, then
`minimalPenalty ρ ≤ α`. -/
theorem minimalPenalty_le_of_forall_sub_le {a : EReal}
    (h : ∀ X, ((∫ ω, -X ω ∂(Q : Measure Ω) : ℝ) : EReal) - a ≤ ρ X) : minimalPenalty ρ Q ≤ a := by
  refine minimalPenalty_le_iff.2 fun Y hY => ?_
  have h0 : ((∫ ω, -Y ω ∂(Q : Measure Ω) : ℝ) : EReal) - a ≤ 0 :=
    (h Y).trans (EReal.coe_nonpos.2 (mem_acceptanceSet.1 hY))
  simpa using (EReal.sub_le_iff_le_add (.inr EReal.zero_ne_top) (.inr EReal.zero_ne_bot)).1 h0

/-- The expected loss of `t • X` is `t` times that of `X`. -/
private theorem integral_neg_smul (Q : ProbabilityMeasure Ω) (t : ℝ) (X : Ω → ℝ) :
    ∫ ω, -(t • X) ω ∂(Q : Measure Ω) = t * ∫ ω, -X ω ∂(Q : Measure Ω) := by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_neg]
  exact integral_const_mul t _

section Finite

variable [Finite Ω] [DiscreteMeasurableSpace Ω]

/-- On a finite set, adding the constant `m` to a position lowers its expected loss under a
probability measure by `m`. -/
private theorem integral_neg_add_const (Q : ProbabilityMeasure Ω) (X : Ω → ℝ) (m : ℝ) :
    ∫ ω, -(X + Function.const Ω m) ω ∂(Q : Measure Ω) = ∫ ω, -X ω ∂(Q : Measure Ω) - m := by
  simp only [Pi.add_apply, Function.const_apply, neg_add]
  rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul,
    sub_eq_add_neg]

namespace IsMonetaryRiskMeasure

/-- For a monetary risk measure on a finite set, `E_Q[-X] - ρ X` is at most the minimal
penalty, since `X + ρ X` is acceptable. -/
theorem integral_neg_sub_le_minimalPenalty (hρ : IsMonetaryRiskMeasure ρ)
    (Q : ProbabilityMeasure Ω) (X : Ω → ℝ) :
    ((∫ ω, -X ω ∂(Q : Measure Ω) - ρ X : ℝ) : EReal) ≤ minimalPenalty ρ Q := by
  rw [← integral_neg_add_const]
  exact le_minimalPenalty (hρ.add_const_mem_acceptanceSet_iff.2 le_rfl)

/-- For a monetary risk measure on a finite set, the minimal penalty is the supremum of
`E_Q[-X] - ρ X` over all positions `X`. -/
theorem minimalPenalty_eq_iSup (hρ : IsMonetaryRiskMeasure ρ) (Q : ProbabilityMeasure Ω) :
    minimalPenalty ρ Q = ⨆ X, ((∫ ω, -X ω ∂(Q : Measure Ω) - ρ X : ℝ) : EReal) := by
  refine le_antisymm (minimalPenalty_le_iff.2 fun Y hY => ?_)
    (iSup_le (hρ.integral_neg_sub_le_minimalPenalty Q))
  exact (EReal.coe_le_coe_iff.2 (le_sub_self_iff _ |>.2 (mem_acceptanceSet.1 hY))).trans
    (le_iSup_of_le Y le_rfl)

/-- For a monetary risk measure on a finite set, the minimal penalty is at least `-ρ 0`. -/
theorem neg_map_zero_le_minimalPenalty (hρ : IsMonetaryRiskMeasure ρ)
    (Q : ProbabilityMeasure Ω) : ((-ρ 0 : ℝ) : EReal) ≤ minimalPenalty ρ Q := by
  simpa using hρ.integral_neg_sub_le_minimalPenalty Q 0

/-- For a monetary risk measure on a finite set, the minimal penalty is never `⊥`. -/
theorem minimalPenalty_ne_bot (hρ : IsMonetaryRiskMeasure ρ) (Q : ProbabilityMeasure Ω) :
    minimalPenalty ρ Q ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hρ.neg_map_zero_le_minimalPenalty Q)

/-- For a monetary risk measure on a finite set, the minimal penalty of `Q` is nonpositive exactly
when `E_Q[-Y] ≤ ρ Y` for every position `Y`. -/
theorem minimalPenalty_nonpos_iff (hρ : IsMonetaryRiskMeasure ρ) :
    minimalPenalty ρ Q ≤ 0 ↔ ∀ Y, ∫ ω, -Y ω ∂(Q : Measure Ω) ≤ ρ Y := by
  rw [hρ.minimalPenalty_eq_iSup, iSup_le_iff]
  exact forall_congr' fun Y => by rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]

/-- For a monetary risk measure on a finite set, `E_Q[-X] - minimalPenalty ρ Q ≤ ρ X` for every
probability measure `Q` and every position `X`. -/
theorem integral_neg_sub_minimalPenalty_le (hρ : IsMonetaryRiskMeasure ρ)
    (Q : ProbabilityMeasure Ω) (X : Ω → ℝ) :
    ((∫ ω, -X ω ∂(Q : Measure Ω) : ℝ) : EReal) - minimalPenalty ρ Q ≤ ρ X := by
  refine EReal.sub_le_of_le_add ?_
  have h := hρ.integral_neg_sub_le_minimalPenalty Q X
  rw [EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))] at h
  rwa [add_comm]

/-- On a finite set, a linear functional `ℓ` that supports a monetary risk measure at some
position `X`, in the sense that `ρ X + ℓ (Y - X) ≤ ρ Y` for every `Y`, is the expected loss
`Y ↦ E_Q[-Y]` under some probability measure `Q`: monotonicity makes the weights nonnegative and
cash invariance makes them sum to `1`. -/
theorem exists_probabilityMeasure_eq_integral_neg (hρ : IsMonetaryRiskMeasure ρ)
    (ℓ : (Ω → ℝ) →ₗ[ℝ] ℝ) (h : ∀ Y, ρ X + ℓ (Y - X) ≤ ρ Y) :
    ∃ Q : ProbabilityMeasure Ω, ∀ Y, ℓ Y = ∫ ω, -Y ω ∂(Q : Measure Ω) := by
  classical
  have := Fintype.ofFinite Ω
  set w : Ω → ℝ := fun ω => -ℓ (Pi.single ω 1)
  have hℓ (Y : Ω → ℝ) : ℓ Y = -∑ ω, w ω * Y ω := by
    have hs (ω : Ω) : (fun j => if ω = j then (1 : ℝ) else 0) = Pi.single ω 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    simp [ℓ.pi_apply_eq_sum_univ Y, w, hs, mul_comm]
  have hw (ω : Ω) : 0 ≤ w ω := by
    have h1 := h (X + Pi.single ω 1)
    have h2 := hρ.antitone (le_add_of_nonneg_right (Pi.single_nonneg.2 zero_le_one) :
      X ≤ X + Pi.single ω 1)
    rw [add_sub_cancel_left] at h1
    simp only [w]
    linarith
  have hsum : ∑ ω, w ω = 1 := by
    have hc (m : ℝ) : -(m * ∑ ω, w ω) ≤ -m := by
      have := h (X + Function.const Ω m)
      rw [add_sub_cancel_left, hρ.map_add_const, hℓ] at this
      simp only [Function.const_apply] at this
      rw [Finset.mul_sum]
      simp only [mul_comm m]
      linarith
    have h1 := hc 1
    have h2 := hc (-1)
    simp only [one_mul, neg_mul, neg_neg] at h1 h2
    linarith
  let p : PMF Ω := PMF.ofFintype (fun ω => ENNReal.ofReal (w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hw ω, hsum, ENNReal.ofReal_one])
  refine ⟨⟨p.toMeasure, inferInstance⟩, fun Y => ?_⟩
  rw [hℓ, ProbabilityMeasure.coe_mk, integral_neg, PMF.integral_eq_sum]
  simp [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw _)]

end IsMonetaryRiskMeasure

/-- **Dual representation of convex risk measures.** On a finite set with the discrete
σ-algebra, for a convex risk measure `ρ` and every position `X`, `ρ X` is the greatest value of
`E_Q[-X] - minimalPenalty ρ Q` over all probability measures `Q`: the supremum is attained. -/
theorem isGreatest_sub_minimalPenalty (hρ : IsConvexRiskMeasure ρ) (X : Ω → ℝ) :
    IsGreatest (range fun Q : ProbabilityMeasure Ω =>
      ((∫ ω, -X ω ∂(Q : Measure Ω) : ℝ) : EReal) - minimalPenalty ρ Q) (ρ X) := by
  have hm := hρ.isMonetaryRiskMeasure
  refine ⟨?_, forall_mem_range.2 fun Q => hm.integral_neg_sub_minimalPenalty_le Q X⟩
  -- a continuous linear subgradient of `ρ` at `X` is the expected loss under some `Q`
  obtain ⟨ℓ, hℓ⟩ := hρ.convexOn.exists_continuousLinearMap_add_le (a := X) Filter.univ_mem
    hm.continuous.continuousAt
  obtain ⟨Q, hQ⟩ := hm.exists_probabilityMeasure_eq_integral_neg (ℓ : (Ω → ℝ) →ₗ[ℝ] ℝ)
    fun Y => hℓ Y (mem_univ Y)
  simp only [ContinuousLinearMap.coe_coe] at hQ
  -- the subgradient inequality bounds the penalty of `Q` by `E_Q[-X] - ρ X`
  have hpen : minimalPenalty ρ Q ≤ ((∫ ω, -X ω ∂(Q : Measure Ω) - ρ X : ℝ) : EReal) := by
    refine minimalPenalty_le_iff.2 fun Y hY => EReal.coe_le_coe_iff.2 ?_
    have h := hℓ Y (mem_univ Y)
    rw [map_sub, hQ, hQ] at h
    linarith [mem_acceptanceSet.1 hY]
  refine ⟨Q, le_antisymm (hm.integral_neg_sub_minimalPenalty_le Q X) ?_⟩
  calc (ρ X : EReal)
      = ((∫ ω, -X ω ∂(Q : Measure Ω) : ℝ) : EReal) -
          ((∫ ω, -X ω ∂(Q : Measure Ω) - ρ X : ℝ) : EReal) := by
        rw [← EReal.coe_sub, sub_sub_cancel]
    _ ≤ _ := EReal.sub_le_sub le_rfl hpen

/-! ### Coherent risk measures -/

/-- On a finite set, the minimal penalty of a coherent risk measure is `0` or `⊤`, since its
acceptance set is a cone. -/
theorem IsCoherentRiskMeasure.minimalPenalty_eq_zero_or_eq_top (hρ : IsCoherentRiskMeasure ρ)
    (Q : ProbabilityMeasure Ω) : minimalPenalty ρ Q = 0 ∨ minimalPenalty ρ Q = ⊤ := by
  have hm := hρ.isMonetaryRiskMeasure
  refine or_iff_not_imp_right.2 fun htop => le_antisymm (hm.minimalPenalty_nonpos_iff.2 fun Y => ?_)
    (by simpa [hρ.map_zero] using hm.neg_map_zero_le_minimalPenalty Q)
  -- `t * (E_Q[-Y] - ρ Y)` is bounded by the finite penalty for every `t ≥ 0`
  set c := (minimalPenalty ρ Q).toReal
  have hc (t : ℝ) (ht : 0 ≤ t) : t * (∫ ω, -Y ω ∂(Q : Measure Ω) - ρ Y) ≤ c := by
    have h := (hm.integral_neg_sub_le_minimalPenalty Q (t • Y)).trans (EReal.le_coe_toReal htop)
    rw [EReal.coe_le_coe_iff, hρ.map_smul ht, integral_neg_smul] at h
    linarith
  by_contra hlt
  have hd : 0 < ∫ ω, -Y ω ∂(Q : Measure Ω) - ρ Y := sub_pos.2 (not_le.1 hlt)
  have h := hc ((|c| + 1) / (∫ ω, -Y ω ∂(Q : Measure Ω) - ρ Y)) (by positivity)
  rw [div_mul_cancel₀ _ hd.ne'] at h
  linarith [le_abs_self c]

/-- **Artzner–Delbaen–Eber–Heath representation.** On a finite set with the discrete σ-algebra,
for a coherent risk measure `ρ` and every position `X`, `ρ X` is the greatest value of `E_Q[-X]`
over the probability measures `Q` of nonpositive (hence zero) minimal penalty. -/
theorem isGreatest_integral_of_isCoherent (hρ : IsCoherentRiskMeasure ρ) (X : Ω → ℝ) :
    IsGreatest ((fun Q : ProbabilityMeasure Ω => ∫ ω, -X ω ∂(Q : Measure Ω)) ''
      {Q | minimalPenalty ρ Q ≤ 0}) (ρ X) := by
  have hm := hρ.isMonetaryRiskMeasure
  refine ⟨?_, forall_mem_image.2 fun Q hQ => hm.minimalPenalty_nonpos_iff.1 hQ X⟩
  obtain ⟨Q, hQ⟩ := (isGreatest_sub_minimalPenalty hρ.isConvexRiskMeasure X).1
  have h0 : minimalPenalty ρ Q = 0 :=
    (hρ.minimalPenalty_eq_zero_or_eq_top Q).resolve_right fun htop => by
      simp [htop, EReal.sub_top] at hQ
  refine ⟨Q, h0.le, ?_⟩
  simpa [h0] using hQ

/-- On a finite set with the discrete σ-algebra, the supremum of the expected losses `E_Q[-X]`
over a nonempty set `𝒬` of probability measures is a coherent risk measure. -/
theorem isCoherent_sSup_integral (𝒬 : Set (ProbabilityMeasure Ω)) (h𝒬 : 𝒬.Nonempty) :
    IsCoherentRiskMeasure fun X : Ω → ℝ =>
      sSup ((fun Q : ProbabilityMeasure Ω => ∫ ω, -X ω ∂(Q : Measure Ω)) '' 𝒬) := by
  set σ : (Ω → ℝ) → ℝ := fun X => sSup ((fun Q : ProbabilityMeasure Ω =>
    ∫ ω, -X ω ∂(Q : Measure Ω)) '' 𝒬)
  -- the expected losses of a position are bounded by its largest loss
  have hbdd (X : Ω → ℝ) :
      BddAbove ((fun Q : ProbabilityMeasure Ω => ∫ ω, -X ω ∂(Q : Measure Ω)) '' 𝒬) := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun ω => -X ω).bddAbove
    refine ⟨M, forall_mem_image.2 fun Q _ => ?_⟩
    calc ∫ ω, -X ω ∂(Q : Measure Ω) ≤ ∫ _, M ∂(Q : Measure Ω) :=
          integral_mono .of_finite .of_finite fun ω => hM (mem_range_self ω)
      _ = M := by simp
  have hle (X : Ω → ℝ) {Q : ProbabilityMeasure Ω} (hQ : Q ∈ 𝒬) :
      ∫ ω, -X ω ∂(Q : Measure Ω) ≤ σ X :=
    le_csSup (hbdd X) (mem_image_of_mem _ hQ)
  have hsup {X : Ω → ℝ} {c : ℝ} (h : ∀ Q ∈ 𝒬, ∫ ω, -X ω ∂(Q : Measure Ω) ≤ c) : σ X ≤ c :=
    csSup_le (h𝒬.image _) (forall_mem_image.2 h)
  refine IsMonetaryRiskMeasure.isCoherentRiskMeasure
    (isMonetaryRiskMeasure_iff.2 ⟨fun X Y hXY => ?_, fun X m => ?_⟩)
    (fun t ht X => ?_) fun X Y => ?_
  · exact hsup fun Q hQ => (integral_mono .of_finite .of_finite fun ω => neg_le_neg (hXY ω)).trans
      (hle X hQ)
  · refine le_antisymm (hsup fun Q hQ => ?_) ?_
    · rw [integral_neg_add_const]
      exact sub_le_sub_right (hle X hQ) m
    · refine sub_le_iff_le_add.2 (hsup fun Q hQ => ?_)
      have := hle (X + Function.const Ω m) hQ
      rw [integral_neg_add_const] at this
      linarith
  · have himage : (fun Q : ProbabilityMeasure Ω => ∫ ω, -(t • X) ω ∂(Q : Measure Ω)) '' 𝒬 =
        t • ((fun Q : ProbabilityMeasure Ω => ∫ ω, -X ω ∂(Q : Measure Ω)) '' 𝒬) := by
      rw [← image_smul, image_image]
      simp only [integral_neg_smul, smul_eq_mul]
    simp only [σ, himage, Real.sSup_smul_of_nonneg ht, smul_eq_mul]
  · refine hsup fun Q hQ => ?_
    have h : ∫ ω, -(X + Y) ω ∂(Q : Measure Ω) =
        ∫ ω, -X ω ∂(Q : Measure Ω) + ∫ ω, -Y ω ∂(Q : Measure Ω) := by
      simp only [Pi.add_apply, neg_add]
      exact integral_add .of_finite .of_finite
    rw [h]
    exact add_le_add (hle X hQ) (hle Y hQ)

end Finite

end TauCeti.Finance
