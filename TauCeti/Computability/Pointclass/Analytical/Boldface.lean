/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Computability.Pointclass.Analytical.Basic
import TauCeti.Computability.SingleOracle.FiniteUse
import TauCeti.Computability.TypeTwo.Composition
import TauCeti.Computability.TypeTwo.Interpreter
import TauCeti.Data.PFun.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Boldface agreement between `Σ¹₁(z)` and analytic sets

A subset `A` of Baire space `ℕ → ℕ` is Mathlib's `MeasureTheory.AnalyticSet` if and only if it is
lightface `Σ¹₁` relative to some oracle stream `z : ℕ → ℕ`
(`TauCeti.AnalyticalPointset.analyticSet_iff_exists_isSigma11In`).

* From `Σ¹₁(z)` to analytic: by finite use of oracle programs, the set of pairs `(y, x)` on which
  `Code.eval (join (join z y) x) c 0` diverges is closed in `(ℕ → ℕ) × (ℕ → ℕ)`, hence analytic,
  and `A` is its projection to the first coordinate.
* From analytic to `Σ¹₁(z)`: a nonempty analytic subset of Baire space is the continuous image of
  `ℕ → ℕ` under some `f`, which is Type-2 computable relative to some advice `z`. Then `y ∈ A`
  holds iff some `x` satisfies `∀ n, f x n = y n`, expressed as the divergence of an unbounded
  search for a coordinate where `f x n ≠ y n`.

## Main results

* `TauCeti.AnalyticalPointset.IsSigma11In.analyticSet`: every `Σ¹₁(z)` subset of Baire space is
  analytic.
* `TauCeti.AnalyticalPointset.exists_isSigma11In_of_analyticSet`: every analytic subset of Baire
  space is `Σ¹₁(z)` for some `z`.
* `TauCeti.AnalyticalPointset.analyticSet_iff_exists_isSigma11In`: the boldface agreement theorem
  on Baire space.
* `TauCeti.AnalyticalPointset.analyticSet_compl_iff_exists_isPi11In`: the dual coanalytic form.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Chapter 3E.
* A. Montalbán, *Computable Structure Theory: Beyond the Arithmetic* (draft of 2025-04-22),
  Chapter IV.
-/

public section

open TauCeti.Oracle.Single TauCeti.TypeTwo

namespace TauCeti.AnalyticalPointset

/-- The map `(y, x) ↦ join (join z y) x` is continuous on Baire space. -/
private theorem continuous_join_left (z : ℕ → ℕ) :
    Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => join (join z p.1) p.2 := by
  refine continuous_pi fun n => ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · simpa only [join_two_mul] using continuous_const (y := z m)
    · have hc : Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 m :=
        (continuous_apply m).comp continuous_fst
      simpa only [join_two_mul, join_two_mul_add_one] using hc
  · have hc : Continuous fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.2 k :=
      (continuous_apply k).comp continuous_snd
    simpa only [join_two_mul_add_one] using hc

/-- The divergence locus of an oracle program on `join (join z y) x` is closed. -/
private theorem isClosed_not_dom_eval (z : ℕ → ℕ) (c : Code) (n : ℕ) :
    IsClosed {p : (ℕ → ℕ) × (ℕ → ℕ) | ¬ (Code.eval (join (join z p.1) p.2 : ℕ →. ℕ) c n).Dom} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  have hdom : (Code.eval (join (join z p.1) p.2 : ℕ →. ℕ) c n).Dom := not_not.1 hp
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨m, hm⟩ := Code.exists_cylinder_mem_eval hv
  refine ⟨(fun q : (ℕ → ℕ) × (ℕ → ℕ) => join (join z q.1) q.2) ⁻¹'
      PiNat.cylinder (join (join z p.1) p.2) m, ?_, ?_, ?_⟩
  · intro q hq
    exact not_not.2 (Part.dom_iff_mem.2 ⟨v, hm _ hq⟩)
  · exact (PiNat.isOpen_cylinder (fun _ => ℕ) _ m).preimage (continuous_join_left z)
  · exact PiNat.self_mem_cylinder _ m

/-- Every `Σ¹₁(z)` subset of Baire space is analytic. -/
theorem IsSigma11In.analyticSet {z : ℕ → ℕ} {A : Set (ℕ → ℕ)}
    (hA : IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A) :
    MeasureTheory.AnalyticSet A := by
  obtain ⟨c, hc⟩ := isSigma11In_iff.1 hA
  let S : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
    {p | ¬ (Code.eval (join (join z p.1) p.2 : ℕ →. ℕ) c 0).Dom}
  have himg : Prod.fst '' S = A := by
    ext y
    simp only [Set.mem_image, Prod.exists, S, Set.mem_ofPred_eq]
    simpa using (hc () y).symm
  rw [← himg]
  exact (isClosed_not_dom_eval z c 0).analyticSet.image_fst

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
  let probe : Code := .comp ceq (.pair (.comp fCode .right) (.comp yCode .right))
  refine ⟨.comp (.rfind' probe) (.pair (.pair .left .right) .zero), fun y x => ?_⟩
  have hprobe : ∀ n, Code.eval (join (join z y) x : ℕ →. ℕ) probe (Nat.pair 0 n) =
      Part.some (if f x n = y n then 1 else 0) := fun n => by
    have hfx : Code.eval (join (join z y) x : ℕ →. ℕ) fCode n = Part.some (f x n) :=
      computesIn_iff.1 (hcomp z y eF eId f id hf (hid y)) x n
    have hyn : Code.eval (join (join z y) x : ℕ →. ℕ) yCode n = Part.some (y n) :=
      computesIn_iff.1 (hcomp z y eId eConst id (fun _ => y) (hid z) (hconst y)) x n
    rw [Code.eval_comp_pair
      (by rw [Code.eval_comp, Code.eval_right, Nat.unpair_pair, PFun.some_bind, hfx]
          exact Part.mem_some _)
      (by rw [Code.eval_comp, Code.eval_right, Nat.unpair_pair, PFun.some_bind, hyn]
          exact Part.mem_some _), hceq]
    simp
  rw [Code.eval_comp, Code.eval_pair_left_right_zero, PFun.some_bind, Code.eval_rfind']
  have hdom : (Part.map (· + 0)
      (Nat.rfind fun n => (fun m => decide (m = 0)) <$>
        Code.eval (join (join z y) x : ℕ →. ℕ) probe (Nat.pair 0 (n + 0)))).Dom ↔
      ∃ n, f x n ≠ y n := by
    trans (Nat.rfind (p := fun n => (fun m => decide (m = 0)) <$>
        Code.eval (join (join z y) x : ℕ →. ℕ) probe (Nat.pair 0 (n + 0)))).Dom
    · simp [Part.dom_iff_mem]
    · refine Nat.rfind_dom.trans ?_
      simp only [Nat.add_zero, hprobe, Part.map_eq_map, Part.map_some, Part.mem_some_iff,
        Part.some_dom, implies_true, and_true]
      exact exists_congr fun n => by by_cases h : f x n = y n <;> simp [h]
  exact (not_congr hdom).trans (by simp [funext_iff])

/-- Every analytic subset of Baire space is `Σ¹₁(z)` for some oracle stream `z`. -/
theorem exists_isSigma11In_of_analyticSet {A : Set (ℕ → ℕ)}
    (hA : MeasureTheory.AnalyticSet A) :
    ∃ z : ℕ → ℕ, IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  by_cases hne : A.Nonempty
  · obtain ⟨f, hf, hrange⟩ := hA.exists_nat_nat_continuous_range_eq hne
    obtain ⟨z, hz⟩ := continuous_iff_exists_type2ComputableIn.1 hf
    obtain ⟨eF, heF⟩ := type2ComputableIn_iff.1 hz
    obtain ⟨c, hc⟩ := exists_code_eq_range_witness heF
    refine ⟨z, isSigma11In_iff.2 ⟨c, fun () y => ?_⟩⟩
    rw [← hrange, Set.mem_range]
    exact exists_congr fun x => (hc y x).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => 0, isSigma11In_iff.2 ⟨.zero, fun () _ => by simp⟩⟩

/-- **Boldface agreement on Baire space.** A subset of `ℕ → ℕ` is analytic if and only if it is
`Σ¹₁(z)` for some real `z : ℕ → ℕ`. -/
theorem analyticSet_iff_exists_isSigma11In (A : Set (ℕ → ℕ)) :
    MeasureTheory.AnalyticSet A ↔ ∃ z : ℕ → ℕ, IsSigma11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A :=
  ⟨exists_isSigma11In_of_analyticSet, fun ⟨_, h⟩ => h.analyticSet⟩

/-- **Boldface agreement for coanalytic sets.** A subset of `ℕ → ℕ` is coanalytic if and only if
it is `Π¹₁(z)` for some real `z : ℕ → ℕ`. -/
theorem analyticSet_compl_iff_exists_isPi11In (A : Set (ℕ → ℕ)) :
    MeasureTheory.AnalyticSet Aᶜ ↔ ∃ z : ℕ → ℕ, IsPi11In z fun q : Unit × (ℕ → ℕ) => q.2 ∈ A := by
  simpa only [← isSigma11In_not_iff, Set.mem_compl_iff] using analyticSet_iff_exists_isSigma11In Aᶜ

end TauCeti.AnalyticalPointset
