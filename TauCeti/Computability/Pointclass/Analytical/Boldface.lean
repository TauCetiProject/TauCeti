/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.SingleOracle.Domain
import TauCeti.Computability.SingleOracle.FiniteUse
import TauCeti.Computability.TypeTwo.Composition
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

/-- From a Type-2 computation of `f` relative to `z`, build a program whose divergence on
`join (join z y) x` characterizes `f x = y`. -/
private theorem exists_code_eq_range_witness {eF : Code} {z : ℕ → ℕ} {f : (ℕ → ℕ) → ℕ → ℕ}
    (hf : ComputesIn z eF f) :
    ∃ c : Code, ∀ y x, ¬ (Code.eval (join (join z y) x : ℕ →. ℕ) c 0).Dom ↔ f x = y := by
  obtain ⟨comp, -, hcomp⟩ := TypeTwo.exists_compose
  obtain ⟨eId, hid⟩ := TypeTwo.exists_forall_computesIn_id
  obtain ⟨eConst, hconst⟩ := TypeTwo.exists_forall_computesIn_const
  obtain ⟨ceq, hceq⟩ := Code.exists_code_of_computable
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)).to_comp
  let fCode : Code := comp eF eId
  let yCode : Code := comp eId eConst
  let probe : Code := .comp ceq (.pair fCode yCode)
  refine ⟨Code.rangeDom probe, fun y x => ?_⟩
  have hprobe : ∀ n, Code.eval (join (join z y) x : ℕ →. ℕ) probe n =
      Part.some (if f x n = y n then 1 else 0) := fun n => by
    have hfx : f x n ∈ Code.eval (join (join z y) x : ℕ →. ℕ) fCode n := by
      rw [computesIn_iff.1 (hcomp z y eF eId f id hf (hid y)) x n]
      exact Part.mem_some _
    have hyn : y n ∈ Code.eval (join (join z y) x : ℕ →. ℕ) yCode n := by
      rw [computesIn_iff.1 (hcomp z y eId eConst id (fun _ => y) (hid z) (hconst y)) x n]
      exact Part.mem_some _
    rw [Code.eval_comp_pair hfx hyn, hceq]
    simp
  have hdom : (Code.eval (join (join z y) x : ℕ →. ℕ) (Code.rangeDom probe) 0).Dom ↔
      ∃ n, f x n ≠ y n := by
    have hmem : (Code.eval (join (join z y) x : ℕ →. ℕ) (Code.rangeDom probe) 0).Dom ↔
        0 ∈ (Code.eval (join (join z y) x : ℕ →. ℕ) probe).ran := by
      simpa [PFun.Dom] using Set.ext_iff.1 (Code.dom_eval_rangeDom (join (join z y) x) probe) 0
    rw [hmem]
    simp only [PFun.ran, Set.mem_ofPred_eq, hprobe, Part.mem_some_iff]
    exact exists_congr fun n => by by_cases h : f x n = y n <;> simp [h]
  exact (not_congr hdom).trans (by simp [funext_iff])

end TauCeti.AnalyticalPointset

namespace MeasureTheory

/-- Every analytic subset of Baire space is `Σ¹₁(z)` for some oracle stream `z`. -/
theorem AnalyticSet.exists_isSigma11In {A : Set (ℕ → ℕ)} (hA : AnalyticSet A) :
    ∃ z : ℕ → ℕ, TauCeti.AnalyticalPointset.IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  by_cases hne : A.Nonempty
  · obtain ⟨f, hf, hrange⟩ := hA.exists_nat_nat_continuous_range_eq hne
    obtain ⟨z, hz⟩ := TauCeti.TypeTwo.continuous_iff_exists_type2ComputableIn.1 hf
    obtain ⟨eF, heF⟩ := TauCeti.TypeTwo.type2ComputableIn_iff.1 hz
    obtain ⟨c, hc⟩ := TauCeti.AnalyticalPointset.exists_code_eq_range_witness heF
    refine ⟨z, TauCeti.AnalyticalPointset.isSigma11In_iff.2 ⟨c, fun () y => ?_⟩⟩
    rw [← hrange, Set.mem_range, Encodable.encode_star]
    exact exists_congr fun x => (hc y x).symm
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
