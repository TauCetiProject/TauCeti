/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Nonvanishing
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Density
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.Order.Northcott.Int
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LocalSquareClass

/-!
# The even Goldfeld conjecture

For an elliptic curve over the rationals, the even part of Goldfeld's conjecture predicts
that exactly half of its quadratic twists have analytic rank zero. We count fundamental
discriminants of both signs by absolute value, including the trivial character. The predicate
`WeierstrassCurve.LNonvanishingAtOne` refers to the entire continuation of each twist's
arithmetic L-series.

The trace and norm `(0, -d)` give discriminant `4d`, hence the square class of `d`.
Reindexing by signed squarefree radicands preserves the twist up to isomorphism, but changes
the height. For instance the radicands `3` and `-3` have heights `12` and `3`, respectively.

## Main results

* `WeierstrassCurve.evenGoldfeld_iff_tendsto` gives the finite counts at natural cutoffs.
* `WeierstrassCurve.evenGoldfeld_iff_analyticOrderNatAt_eq_zero` identifies the rank-zero
  formulation, including existence of the continuation for each twist counted.
* `WeierstrassCurve.evenGoldfeld_iff_of_finite_symmDiff` permits finite changes to both counts.
* `WeierstrassCurve.variableChange_evenGoldfeld_iff` gives invariance under change of model.
* `WeierstrassCurve.evenGoldfeld_iff_squarefree` gives the signed squarefree parametrization
  with the height pulled back from the fundamental discriminant.

## References

* A. Burungale, Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin and
  Rubin*, Ann. of Math. 203 (2026), §1.0.2, Theorem 1.2 and footnote 1.
-/

public section

open Filter Topology TauCeti TauCeti.ArithmeticFamily TauCeti.Multiquadratic

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ)

/-- The even Goldfeld proposition for `E`. Among fundamental discriminants `d` of either sign,
ordered by `|d|`, the twists by `d` with nonzero central L-value have density one half.
The reference family includes the trivial character `d = 1`. -/
def EvenGoldfeld : Prop :=
  (ofNat Int.natAbs).HasDensity
    {d : ℤ | (E.quadraticTwistOf 0 (-(d : ℚ))).LNonvanishingAtOne}
    {d : ℤ | d.IsFundamentalDiscr} (1 / 2)

/-- `E.EvenGoldfeld` says that twists with nonvanishing L-function at `1` have relative density
one half among fundamental discriminants ordered by absolute value. -/
theorem evenGoldfeld_def :
    E.EvenGoldfeld ↔ (ofNat Int.natAbs).HasDensity
      {d : ℤ | (E.quadraticTwistOf 0 (-(d : ℚ))).LNonvanishingAtOne}
      {d : ℤ | d.IsFundamentalDiscr} (1 / 2) := .rfl

open scoped Classical in
/-- The even Goldfeld proposition as an exact limit of unweighted counts in `[-X, X]`. -/
theorem evenGoldfeld_iff_tendsto :
    E.EvenGoldfeld ↔ Tendsto (fun X : ℕ ↦
      (((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ ↦ d.IsFundamentalDiscr ∧
        (E.quadraticTwistOf 0 (-(d : ℚ))).LNonvanishingAtOne).card : ℝ) /
      ((Finset.Icc (-(X : ℤ)) X).filter Int.IsFundamentalDiscr).card) atTop (𝓝 (1 / 2)) := by
  rw [evenGoldfeld_def, hasDensity_ofNat_iff]
  simp only [ratio_apply, count_eq_card_filter, heightLE_ofNat, normLE_natAbs_natCast,
    Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]

/-- The same density counts twists with an entire continuation of analytic rank zero. -/
theorem evenGoldfeld_iff_analyticOrderNatAt_eq_zero :
    E.EvenGoldfeld ↔ (ofNat Int.natAbs).HasDensity
      {d : ℤ | ∃ F : ℂ → ℂ, LSeries.IsContinuationOn
        ((↑) ∘ (E.quadraticTwistOf 0 (-(d : ℚ))).LFunction) F Set.univ ∧
          analyticOrderNatAt F 1 = 0} {d : ℤ | d.IsFundamentalDiscr} (1 / 2) := by
  simp only [evenGoldfeld_def, lNonvanishingAtOne_iff_exists_analyticOrderNatAt_eq_zero]

/-- Finite changes to either count preserve the even Goldfeld proposition. Membership in
`S` outside the new sample `T` is immaterial. -/
theorem evenGoldfeld_iff_of_finite_symmDiff {S T : Set ℤ}
    (hS : (symmDiff ({d : ℤ | (E.quadraticTwistOf 0 (-(d : ℚ))).LNonvanishingAtOne} ∩
      {d : ℤ | d.IsFundamentalDiscr}) (S ∩ T)).Finite)
    (hT : (symmDiff {d : ℤ | d.IsFundamentalDiscr} T).Finite) :
    E.EvenGoldfeld ↔ (ofNat Int.natAbs).HasDensity S T (1 / 2) := by
  have hinf : {d : ℤ | d.IsFundamentalDiscr}.Infinite := by
    refine Set.Infinite.mono ?_ (infinite_isFundamentalDiscr_isSquare_div ∅ (fun _ ↦ 1) 1)
    exact fun _ h ↦ h.1
  rw [evenGoldfeld_def]
  exact hasDensity_iff_of_finite_symmDiff hinf hT hS

/-- Omitting the trivial character gives the same proposition. -/
theorem evenGoldfeld_iff_ne_one :
    E.EvenGoldfeld ↔ (ofNat Int.natAbs).HasDensity
      {d : ℤ | (E.quadraticTwistOf 0 (-(d : ℚ))).LNonvanishingAtOne}
      {d : ℤ | d.IsFundamentalDiscr ∧ d ≠ 1} (1 / 2) := by
  have h : (symmDiff {d : ℤ | d.IsFundamentalDiscr} {d | d.IsFundamentalDiscr ∧ d ≠ 1}).Finite :=
    (Set.finite_singleton 1).subset (by simp only [Set.symmDiff_def]; grind)
  refine E.evenGoldfeld_iff_of_finite_symmDiff ?_ h
  rw [← Set.inter_symmDiff_distrib_left]
  exact h.inter_of_right _

/-- Two curves with the same arithmetic L-functions at every fundamental twist satisfy
the even Goldfeld proposition together. -/
theorem evenGoldfeld_congr {E E' : WeierstrassCurve ℚ}
    (h : ∀ d : ℤ, d.IsFundamentalDiscr →
      (E.quadraticTwistOf 0 (-(d : ℚ))).LFunction = (E'.quadraticTwistOf 0 (-(d : ℚ))).LFunction) :
    E.EvenGoldfeld ↔ E'.EvenGoldfeld := by
  rw [evenGoldfeld_def, evenGoldfeld_def]
  exact hasDensity_congr fun d hd ↦ lNonvanishingAtOne_congr (h d hd)

/-- The even Goldfeld proposition for an elliptic curve is independent of its Weierstrass
model. -/
@[simp]
theorem variableChange_evenGoldfeld_iff (C : VariableChange ℚ) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : (C • E).EvenGoldfeld ↔ E.EvenGoldfeld := by
  refine evenGoldfeld_congr fun d hd ↦ ?_
  have hd₀ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne_zero
  have := E.isElliptic_quadraticTwistOf 0 (-(d : ℚ)) (by simp [hd₀])
  obtain ⟨C', hC⟩ := E.exists_smul_quadraticTwistOf_eq_quadraticTwistOf_smul 0 (-(d : ℚ)) C
  rw [← hC, variableChange_LFunction]

/-- Count signed squarefree radicands `m` with height `|m|` for `m ≡ 1 mod 4` and `4|m|`
otherwise. The twist itself can be taken at `m` in both cases. -/
theorem evenGoldfeld_iff_squarefree [E.IsElliptic] :
    E.EvenGoldfeld ↔
      ((ofNat Int.natAbs).comap
        (⟨fundamentalDiscriminant, fundamentalDiscriminant_injective⟩ : ℤ ↪ ℤ)).HasDensity
        {m : ℤ | (E.quadraticTwistOf 0 (-(m : ℚ))).LNonvanishingAtOne}
        {m : ℤ | Squarefree m} (1 / 2) := by
  let f : ℤ ↪ ℤ := ⟨fundamentalDiscriminant, fundamentalDiscriminant_injective⟩
  have him : {d : ℤ | d.IsFundamentalDiscr} = f '' {m : ℤ | Squarefree m} :=
    Set.ext fun _ ↦ isFundamentalDiscr_iff_exists_squarefree
  rw [evenGoldfeld_def, him, hasDensity_image_iff f.injective.injOn]
  refine hasDensity_congr fun m hm ↦ ?_
  have hm₀ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Squarefree.ne_zero hm)
  have := E.isElliptic_quadraticTwistOf 0 (-(m : ℚ)) (by simp [hm₀])
  obtain ⟨c, hc, he⟩ := exists_sq_mul_eq_fundamentalDiscriminant m
  have hc₀ : IsUnit (c : ℚ) := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwistOf_eq 0 (-(m : ℚ)) 0 hc₀
  have hfm : f m = c ^ 2 * m := he.symm
  simpa [Set.mem_preimage, hC, hfm] using variableChange_lNonvanishingAtOne_iff C
    (E.quadraticTwistOf 0 (-(m : ℚ)))

end WeierstrassCurve
