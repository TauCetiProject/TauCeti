/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.RefinedCrossRatio

/-!
# Checks for the refined cross-ratio

The refined cross-ratio remembers the square class that the ordinary cross-ratio forgets. Over
`𝔽₅`, the configurations `(0, ∞, 1, 3)` and `(0, ∞, 2, 1)` of the projective line in column
coordinates differ by the matrix `diag(1, 2)`, whose determinant `2` is not a square:

* their cross-ratios agree, both being `3`
  (`TauCeti.RefinedCrossRatioChecks.crossRatio_zero_infty_two_one_zmod_five`);
* their refined cross-ratios `⟨2⟩[3]` and `[3]` differ, as the first refined boundary `λ₁`
  separates them
  (`TauCeti.RefinedCrossRatioChecks.refinedCrossRatio_zero_infty_two_one_ne_zmod_five`).

The normalizations `(0, ∞, 1, x) ↦ [x]` and `(0, ∞, a, b) ↦ ⟨a⟩[b/a]` are
`TauCeti.refinedCrossRatio_zero_infty_one` and `TauCeti.refinedCrossRatio_zero_infty`.
-/

public section

namespace TauCeti.RefinedCrossRatioChecks

open _root_.Projectivization
open scoped LinearAlgebra.Projectivization

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `𝔽₅` the configurations `(0, ∞, 2, 1)` and `(0, ∞, 1, 3)` have the same cross-ratio `3`.
The first is the image of the second under `diag(1, 2)`. -/
theorem crossRatio_zero_infty_two_one_zmod_five :
    (mk (ZMod 5) ![1, 0] (by simp)).crossRatio (mk (ZMod 5) ![0, 1] (by simp))
        (mk (ZMod 5) ![1, 2] (by simp)) (mk (ZMod 5) ![1, 1] (by simp)) =
      (mk (ZMod 5) ![1, 0] (by simp)).crossRatio (mk (ZMod 5) ![0, 1] (by simp))
        (mk (ZMod 5) ![1, 1] (by simp)) (mk (ZMod 5) ![1, 3] (by simp)) := by
  rw [crossRatio_zero_infty, crossRatio_zero_infty_one]
  exact (div_eq_iff (by decide)).2 (by decide)

/-- Over `𝔽₅` the refined cross-ratios `⟨2⟩[3]` of `(0, ∞, 2, 1)` and `[3]` of `(0, ∞, 1, 3)`
differ, although the cross-ratios agree. Since `2 = 2² · 3` and `1 - 3 = 3`, the first refined
boundary sends them to `ε(ε - 1)²` and `(ε - 1)²`, where `ε = ⟨3⟩`. As `ε² = 1`, their difference
is `(ε - 1)³ = 4(ε - 1)`, which does not vanish because `3` is not a square. -/
theorem refinedCrossRatio_zero_infty_two_one_ne_zmod_five :
    refinedCrossRatio (mk (ZMod 5) ![1, 0] (by simp)) (mk (ZMod 5) ![0, 1] (by simp))
        (mk (ZMod 5) ![1, 2] (by simp)) (mk (ZMod 5) ![1, 1] (by simp)) ≠
      refinedCrossRatio (mk (ZMod 5) ![1, 0] (by simp)) (mk (ZMod 5) ![0, 1] (by simp))
        (mk (ZMod 5) ![1, 1] (by simp)) (mk (ZMod 5) ![1, 3] (by simp)) := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 3 := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : (ZMod 5)ˣ, (w : ZMod 5) = 2 := ⟨⟨2, 3, by decide, by decide⟩, rfl⟩
  have hsq : ¬IsSquare u := by
    rintro ⟨t, ht⟩
    have h : (t : ZMod 5) * t = 3 := by rw [← Units.val_mul, ← ht, hu]
    have : ∀ a : ZMod 5, a * a ≠ 3 := by decide
    exact this _ h
  have h2 : unitSquareClass (ZMod 5) 2 = ElementaryTwoQuotientGroupRing.of _ u := by
    rw [show (2 : ZMod 5) = w * w * u by rw [hw, hu]; decide, unitSquareClass_mul_self_mul,
      unitSquareClass_coe]
  rw [refinedCrossRatio_zero_infty, refinedCrossRatio_zero_infty_one,
    (div_eq_iff (by decide : (2 : ZMod 5) ≠ 0)).2 (by decide : (1 : ZMod 5) = 3 * 2), h2, ← hu]
  intro h
  have h' := congrArg (refinedPreBloch.refinedBoundary1 (ZMod 5)) h
  rw [map_smul, refinedPreBloch.refinedBoundary1_refinedPreBlochSymbol_coe (v := u)
    (by rw [hu]; decide), smul_eq_mul] at h'
  -- Since `ε² = 1`, the two values differ by `(ε - 1)³ = 4 (ε - 1)`.
  have h4 : (4 : ℤ) • (1 - ElementaryTwoQuotientGroupRing.of _ u) = 0 := by
    rw [zsmul_eq_mul]
    linear_combination -h' +
      (ElementaryTwoQuotientGroupRing.of _ u - 3) * ElementaryTwoQuotientGroupRing.of_mul_of_self u
  have hne : elementaryTwoQuotientMk u ≠ 0 := (elementaryTwoQuotientMk_eq_zero_iff u).not.2 hsq
  have h3 := congrArg (fun r => r.coeff 0) h4
  rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sub] at h3
  simp [ElementaryTwoQuotientGroupRing.of_apply, AddMonoidAlgebra.one_def,
    Finsupp.single_eq_of_ne hne.symm] at h3

end TauCeti.RefinedCrossRatioChecks
