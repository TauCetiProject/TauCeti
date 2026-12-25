/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Obstruction
public import TauCeti.NumberTheory.QuadraticForm.Global.WittLocalization

/-!
# A nonzero Witt class over `ℚ` that vanishes at the real place

The ternary forms `⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` over `ℚ` have different Witt classes, so the Witt
class of `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` is nonzero. The difference is seen at the finite places above
`2` and `3`, where `⟨1, 1, -3⟩` is anisotropic while `⟨1, 1, -1⟩` is isotropic. Two forms of the
same rank have the same Witt class exactly when they are isometric (Witt cancellation), so the
localizations there have different Witt classes. At the real place the two forms are isometric, so
the Witt class of `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` vanishes there: the real signature does not detect
it, and the global-to-local map of Witt rings `TauCeti.WittRing.globalToLocal` needs its finite
components.

## Main results

All in the namespace `TauCeti.NumberField.QuadraticForm`:

* `wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq`: the Witt class of
  `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` is the Witt class of `⟨1, 1, -3⟩` minus that of `⟨1, 1, -1⟩`.
* `globalToLocal_wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_fst_ne_zero`,
  `globalToLocal_wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_snd_eq_zero`: its
  image in the Witt ring of the completion is nonzero at the finite places above `2` and `3`, and
  zero at every real place.
* `wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_ne_zero`: the Witt class of
  `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` over `ℚ` is nonzero.
* `wittClass_sumTwoSquaresSubThreeSq_ne_sumTwoSquaresSubSq`: `⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` have
  different Witt classes over `ℚ`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter I, §4, and Chapter II, §1.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §42 and §66.
-/

public section

open IsDedekindDomain NumberField QuadraticMap

namespace TauCeti.NumberField.QuadraticForm

/-- The Witt class of `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` is the Witt class of `⟨1, 1, -3⟩` minus the Witt
class of `⟨1, 1, -1⟩`. -/
theorem wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq :
    wittClass (formClass (sumTwoSquaresSubThreeSq.prod (-sumTwoSquaresSubSq))
        (nondegenerate_sumTwoSquaresSubThreeSq.prod
          ((nondegenerate_neg _).mpr nondegenerate_sumTwoSquaresSubSq))) =
      wittClass (formClass sumTwoSquaresSubThreeSq nondegenerate_sumTwoSquaresSubThreeSq) -
        wittClass (formClass sumTwoSquaresSubSq nondegenerate_sumTwoSquaresSubSq) := by
  rw [formClass_prod _ _ _ ((nondegenerate_neg _).mpr nondegenerate_sumTwoSquaresSubSq), map_add,
    wittClass_formClass_neg, ← sub_eq_add_neg]

/-- **The Witt class of `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` is nonzero at `2` and `3`.** Its image in the
Witt ring of the completion of `ℚ` at the finite place above `2` or `3` is nonzero: there
`⟨1, 1, -3⟩` is anisotropic and `⟨1, 1, -1⟩` is isotropic, so their Witt classes differ. -/
theorem globalToLocal_wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_fst_ne_zero
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (Rat.HeightOneSpectrum.primesEquiv v).val = 2 ∨
      (Rat.HeightOneSpectrum.primesEquiv v).val = 3) :
    (WittRing.globalToLocal ℚ (wittClass (formClass
        (sumTwoSquaresSubThreeSq.prod (-sumTwoSquaresSubSq))
        (nondegenerate_sumTwoSquaresSubThreeSq.prod
          ((nondegenerate_neg _).mpr nondegenerate_sumTwoSquaresSubSq))))).1 v ≠ 0 := by
  rw [wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq, map_sub,
    WittRing.globalToLocal_wittClass_formClass, WittRing.globalToLocal_wittClass_formClass,
    Prod.fst_sub, Pi.sub_apply, sub_ne_zero]
  exact (_root_.QuadraticForm.wittClass_formClass_atFinitePlace_eq_iff_equivalent
    nondegenerate_sumTwoSquaresSubThreeSq nondegenerate_sumTwoSquaresSubSq rfl v).not.mpr
    (not_equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atFinitePlace v hv)

/-- **The Witt class of `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` vanishes at the real place**: its image in the
Witt ring of `ℝ` is zero at every real place of `ℚ`, where `⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` are
isometric. -/
theorem globalToLocal_wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_snd_eq_zero
    (w : {w : InfinitePlace ℚ // w.IsReal}) :
    (WittRing.globalToLocal ℚ (wittClass (formClass
        (sumTwoSquaresSubThreeSq.prod (-sumTwoSquaresSubSq))
        (nondegenerate_sumTwoSquaresSubThreeSq.prod
          ((nondegenerate_neg _).mpr nondegenerate_sumTwoSquaresSubSq))))).2 w = 0 := by
  rw [wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq, map_sub,
    WittRing.globalToLocal_wittClass_formClass, WittRing.globalToLocal_wittClass_formClass,
    Prod.snd_sub, Pi.sub_apply, sub_eq_zero]
  exact (_root_.QuadraticForm.wittClass_formClass_atRealPlace_eq_iff_equivalent
    nondegenerate_sumTwoSquaresSubThreeSq nondegenerate_sumTwoSquaresSubSq rfl w).mpr
    (equivalent_sumTwoSquaresSubThreeSq_sumTwoSquaresSubSq_atRealPlace w)

/-- **A nonzero Witt class over `ℚ`.** The Witt class of `⟨1, 1, -3⟩ ⊥ ⟨-1, -1, 1⟩` over `ℚ` is
nonzero, because it is nonzero at the finite place above `3`. -/
theorem wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_ne_zero :
    wittClass (formClass (sumTwoSquaresSubThreeSq.prod (-sumTwoSquaresSubSq))
        (nondegenerate_sumTwoSquaresSubThreeSq.prod
          ((nondegenerate_neg _).mpr nondegenerate_sumTwoSquaresSubSq))) ≠ 0 := by
  intro h
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, Nat.prime_three⟩
  have hv : Rat.HeightOneSpectrum.primesEquiv v = (⟨3, Nat.prime_three⟩ : Nat.Primes) :=
    Equiv.apply_symm_apply _ _
  refine globalToLocal_wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_fst_ne_zero v
    (Or.inr (by rw [hv])) ?_
  rw [h, map_zero, Prod.fst_zero, Pi.zero_apply]

/-- **`⟨1, 1, -3⟩` and `⟨1, 1, -1⟩` have different Witt classes over `ℚ`**, although they have the
same rank and are isometric at the real place. -/
theorem wittClass_sumTwoSquaresSubThreeSq_ne_sumTwoSquaresSubSq :
    wittClass (formClass sumTwoSquaresSubThreeSq nondegenerate_sumTwoSquaresSubThreeSq) ≠
      wittClass (formClass sumTwoSquaresSubSq nondegenerate_sumTwoSquaresSubSq) := by
  rw [← sub_ne_zero, ← wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq]
  exact wittClass_sumTwoSquaresSubThreeSq_prod_neg_sumTwoSquaresSubSq_ne_zero

end TauCeti.NumberField.QuadraticForm
