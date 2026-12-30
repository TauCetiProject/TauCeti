/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.SingleOracle.FiniteUse
import TauCeti.Computability.TypeTwo.Domain
import TauCeti.Computability.TypeTwo.Interpreter
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Boldface agreement between `Σ¹₁(z)` and analytic sets

A subset `A` of Baire space `ℕ → ℕ` is Mathlib's `MeasureTheory.AnalyticSet` if and only if it is
lightface `Σ¹₁` relative to some oracle stream `z : ℕ → ℕ`
(`Set.analyticSet_iff_exists_isSigma11In`).

* From `Σ¹₁(z)` to analytic: by finite use of oracle programs, the set of pairs `(y, x)` on which
  `Code.eval (join (join z y) x) c 0` diverges is closed in `(ℕ → ℕ) × (ℕ → ℕ)`, hence analytic,
  and `A` is its projection to the first coordinate.
* From analytic to `Σ¹₁(z)`: a nonempty analytic subset of Baire space is the continuous image of
  `ℕ → ℕ` under some `f`, which is Type-2 computable relative to some advice `z`. Then `y ∈ A`
  holds iff some `x` satisfies `∀ n, f x n = y n`, expressed as the divergence of `Code.rangeDom`
  for a probe returning `0` whenever `f x n ≠ y n`.

## Main results

* `TauCeti.AnalyticalPointset.IsSigma11In.analyticSet`: every discrete section of a `Σ¹₁(z)`
  pointset is analytic.
* `MeasureTheory.AnalyticSet.exists_isSigma11In`: every analytic subset of Baire space is
  `Σ¹₁(z)` for some `z`.
* `Set.analyticSet_iff_exists_isSigma11In`: the boldface agreement theorem on Baire space.
* `Set.analyticSet_compl_iff_exists_isPi11In`: the dual coanalytic form.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapter 3E.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.AnalyticalPointset

/-- Every discrete section of a `Σ¹₁(z)` pointset is analytic in Baire space. -/
theorem IsSigma11In.analyticSet {α : Type*} [Primcodable α] {z : ℕ → ℕ}
    {P : α × (ℕ → ℕ) → Prop} (hP : IsSigma11In z P) (a : α) :
    MeasureTheory.AnalyticSet {y | P (a, y)} := by
  obtain ⟨c, hc⟩ := isSigma11In_iff.1 hP
  let φ : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ := fun p => join (join z p.1) p.2
  have hφ : Continuous φ :=
    continuous_join.comp ((continuous_join.comp (continuous_const.prodMk continuous_fst)).prodMk
      continuous_snd)
  let S : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    φ ⁻¹' {O : ℕ → ℕ | ¬ (Code.eval (O : ℕ →. ℕ) c (Encodable.encode a)).Dom}
  have himg : Prod.fst '' S = {y | P (a, y)} := by
    ext y
    simp only [Set.mem_image, Prod.exists, S, Set.mem_preimage, Set.mem_ofPred_eq, φ]
    simpa using (hc a y).symm
  rw [← himg]
  exact ((c.isClosed_not_dom_eval (Encodable.encode a)).preimage hφ).analyticSet.image_fst

end TauCeti.AnalyticalPointset

namespace MeasureTheory

/-- Every analytic subset of Baire space is `Σ¹₁(z)` for some oracle stream `z`. -/
theorem AnalyticSet.exists_isSigma11In {A : Set (ℕ → ℕ)} (hA : AnalyticSet A) :
    ∃ z : ℕ → ℕ, TauCeti.AnalyticalPointset.IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  by_cases hne : A.Nonempty
  · obtain ⟨f, hf, hrange⟩ := hA.exists_nat_nat_continuous_range_eq hne
    obtain ⟨z, hz⟩ := TauCeti.TypeTwo.continuous_iff_exists_type2ComputableIn.1 hf
    obtain ⟨eF, heF⟩ := TauCeti.TypeTwo.type2ComputableIn_iff.1 hz
    obtain ⟨c, hc⟩ := heF.exists_code_not_dom_eval_iff_eq
    refine ⟨z, TauCeti.AnalyticalPointset.isSigma11In_iff.2 ⟨c, fun () y => ?_⟩⟩
    rw [← hrange, Set.mem_range]
    exact exists_congr fun x => (hc y x (Encodable.encode ())).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => 0, TauCeti.AnalyticalPointset.isSigma11In_iff.2 ⟨.zero, fun () _ => by simp⟩⟩

end MeasureTheory

namespace Set

/-- **Boldface agreement on Baire space.** A subset of `ℕ → ℕ` is analytic if and only if it is
`Σ¹₁(z)` for some real `z : ℕ → ℕ`. -/
theorem analyticSet_iff_exists_isSigma11In (A : Set (ℕ → ℕ)) :
    MeasureTheory.AnalyticSet A ↔
      ∃ z : ℕ → ℕ, TauCeti.AnalyticalPointset.IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A :=
  ⟨MeasureTheory.AnalyticSet.exists_isSigma11In, fun ⟨_, h⟩ => by simpa using h.analyticSet ()⟩

/-- **Boldface agreement for coanalytic sets.** A subset of `ℕ → ℕ` is coanalytic if and only if
it is `Π¹₁(z)` for some real `z : ℕ → ℕ`. -/
theorem analyticSet_compl_iff_exists_isPi11In (A : Set (ℕ → ℕ)) :
    MeasureTheory.AnalyticSet Aᶜ ↔
      ∃ z : ℕ → ℕ, TauCeti.AnalyticalPointset.IsPi11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  simpa only [← TauCeti.AnalyticalPointset.isSigma11In_not_iff, Set.mem_compl_iff] using
    analyticSet_iff_exists_isSigma11In Aᶜ

end Set
