/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Independent identically distributed families

A family `X : ι → Ω → E` of random variables, indexed by any type, is *independent and identically
distributed with law `P`* (`TauCeti.IsIndependentIdenticallyDistributed μ X P`) if every `X i` is
measurable, the family is mutually independent under `μ`, and every `X i` has law `P`.

Measurable statistics `f ∘ X i` of an i.i.d. family are again i.i.d., with law `P.map f`; the
members are pairwise independent and identically distributed (`ProbabilityTheory.IdentDistrib`),
and the joint law of finitely many of them is the product `Measure.pi (fun _ ↦ P)`.

## Main definitions

* `TauCeti.IsIndependentIdenticallyDistributed μ X P`: `X` is an i.i.d. family with law `P`.

## Main results

* `TauCeti.IsIndependentIdenticallyDistributed.comp`: measurable statistics of an i.i.d. family
  are i.i.d.
* `TauCeti.IsIndependentIdenticallyDistributed.hasLaw`: every member has the common law, as a
  `ProbabilityTheory.HasLaw` statement.
* `TauCeti.IsIndependentIdenticallyDistributed.indepFun`,
  `TauCeti.IsIndependentIdenticallyDistributed.identDistrib`: pairwise independence and identical
  distribution.
* `TauCeti.IsIndependentIdenticallyDistributed.map_pi`,
  `TauCeti.isIndependentIdenticallyDistributed_iff_map_eq_pi`,
  `TauCeti.IsIndependentIdenticallyDistributed.map_fin`: the joint law of finitely many members
  is `Measure.pi`.
* `MeasureTheory.Measure.isIndependentIdenticallyDistributed_eval_pi`,
  `MeasureTheory.Measure.isIndependentIdenticallyDistributed_eval_infinitePi`: the coordinates of
  a product of copies of the same probability measure `P` are i.i.d. with law `P`.
* `MeasureTheory.Measure.integral_natCast_eval_infinitePi`,
  `MeasureTheory.Measure.variance_natCast_eval_infinitePi`: the mean and the variance of each
  coordinate of a product of copies of a law on `ℕ` are those of this law.
* `TauCeti.IsIndependentIdenticallyDistributed.measure_eq_zero_or_one_of_ae_eq`: if two distinct
  members coincide almost surely, the law takes only the values `0` and `1`.

* `MeasureTheory.Measure.exists_iIndepFun_Lp`: a law with finite `Lᵖ` norm admits independent
  copies in `Lᵖ` on a probability space in a prescribed universe when the index type and values
  fit in that universe.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §2.2,
  Proposition 2.16 and the remark following it, pp. 15–16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E F ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} {X : ι → Ω → E} {P : Measure E}

/-- The family `X : ι → Ω → E` is *independent and identically distributed with law `P`* under
`μ`: every `X i` is measurable, the family is mutually independent, and every `X i` has law `P`.
-/
def IsIndependentIdenticallyDistributed (μ : Measure Ω) (X : ι → Ω → E) (P : Measure E) : Prop :=
  (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ ∀ i, μ.map (X i) = P

/-- The defining property of `TauCeti.IsIndependentIdenticallyDistributed`. -/
theorem isIndependentIdenticallyDistributed_def :
    IsIndependentIdenticallyDistributed μ X P ↔
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ ∀ i, μ.map (X i) = P :=
  Iff.rfl

namespace IsIndependentIdenticallyDistributed

/-- The members of an i.i.d. family are measurable. -/
theorem measurable (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) : Measurable (X i) :=
  h.1 i

/-- An i.i.d. family is mutually independent. -/
theorem iIndepFun (h : IsIndependentIdenticallyDistributed μ X P) : iIndepFun X μ :=
  h.2.1

/-- Every member of an i.i.d. family has the common law. -/
theorem map_eq (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) : μ.map (X i) = P :=
  h.2.2 i

/-- Every member of an i.i.d. family has the common law, in the form of
`ProbabilityTheory.HasLaw`. -/
theorem hasLaw (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) : HasLaw (X i) P μ :=
  ⟨(h.measurable i).aemeasurable, h.map_eq i⟩

/-- The common law of a nonempty i.i.d. family is a probability measure. -/
theorem isProbabilityMeasure (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) :
    IsProbabilityMeasure P :=
  (h.hasLaw i).isProbabilityMeasure_iff.1 h.iIndepFun.isProbabilityMeasure

/-- Distinct members of an i.i.d. family are independent. -/
theorem indepFun (h : IsIndependentIdenticallyDistributed μ X P) {i j : ι} (hij : i ≠ j) :
    IndepFun (X i) (X j) μ :=
  h.iIndepFun.indepFun hij

/-- The members of an i.i.d. family are identically distributed. -/
theorem identDistrib (h : IsIndependentIdenticallyDistributed μ X P) (i j : ι) :
    IdentDistrib (X i) (X j) μ μ :=
  (h.hasLaw i).identDistrib (h.hasLaw j)

/-- Measurable statistics `f ∘ X i` of an i.i.d. family are i.i.d., with law `P.map f`. -/
theorem comp (h : IsIndependentIdenticallyDistributed μ X P) {f : E → F} (hf : Measurable f) :
    IsIndependentIdenticallyDistributed μ (fun i ↦ f ∘ X i) (P.map f) :=
  ⟨fun i ↦ hf.comp (h.measurable i), h.iIndepFun.comp (fun _ ↦ f) fun _ ↦ hf,
    fun i ↦ ((hasLaw_map hf.aemeasurable).comp (h.hasLaw i)).map_eq⟩

/-- A subfamily, reindexed injectively, of an i.i.d. family is i.i.d. -/
theorem precomp (h : IsIndependentIdenticallyDistributed μ X P) {g : κ → ι}
    (hg : Function.Injective g) :
    IsIndependentIdenticallyDistributed μ (fun k ↦ X (g k)) P :=
  ⟨fun k ↦ h.measurable (g k), h.iIndepFun.precomp hg, fun k ↦ h.map_eq (g k)⟩

/-- The joint law of a finite i.i.d. family is the product of the common law. -/
theorem map_pi [Fintype ι] (h : IsIndependentIdenticallyDistributed μ X P) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : ι ↦ P :=
  (h.iIndepFun.hasLaw_pi h.hasLaw).map_eq

/-- The joint law of the first `n` members `(X 0, …, X (n - 1))` of an i.i.d. sequence is the
product of the common law. -/
theorem map_fin {X : ℕ → Ω → E} (h : IsIndependentIdenticallyDistributed μ X P) (n : ℕ) :
    μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ P :=
  (h.precomp Fin.val_injective).map_pi

/-- If two distinct members of an i.i.d. family agree almost surely, then their common law
takes only the values `0` and `1`, even on nonmeasurable sets. -/
theorem measure_eq_zero_or_one_of_ae_eq (h : IsIndependentIdenticallyDistributed μ X P) {i j : ι}
    (hij : i ≠ j) (hX : X i =ᵐ[μ] X j) (s : Set E) : P s = 0 ∨ P s = 1 := by
  have := h.iIndepFun.isProbabilityMeasure
  -- `s` has the measure of its measurable hull.
  have hs := measurableSet_toMeasurable P s
  have hmap := Measure.map_apply (μ := μ) (h.measurable i) hs
  rw [h.map_eq, measure_toMeasurable] at hmap
  rw [hmap]
  have hind := (h.indepFun hij).congr Filter.EventuallyEq.rfl hX.symm
  rw [IndepFun_iff_Indep] at hind
  exact measure_eq_zero_or_one_of_indep_self hind (comap_measurable (X i) hs)

end IsIndependentIdenticallyDistributed

/-- On a probability space, a finite family of measurable random variables is i.i.d. with law `P`,
a σ-finite measure, if and only if its joint law is the product `Measure.pi (fun _ ↦ P)`. -/
theorem isIndependentIdenticallyDistributed_iff_map_eq_pi [Fintype ι] [IsProbabilityMeasure μ]
    [SigmaFinite P] (hX : ∀ i, Measurable (X i)) :
    IsIndependentIdenticallyDistributed μ X P ↔
      μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : ι ↦ P := by
  refine ⟨IsIndependentIdenticallyDistributed.map_pi, fun hpi ↦ ?_⟩
  have hlaw : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : ι ↦ P) μ :=
    ⟨(Measurable.of_eval hX).aemeasurable, hpi⟩
  have hP (i : ι) : IsProbabilityMeasure P :=
    have : Nonempty ι := ⟨i⟩
    hlaw.isProbabilityMeasure_of_pi
  obtain ⟨hind, hmarg⟩ :=
    (@Probability.hasLaw_pi_iff _ _ _ _ _ _ (fun _ ↦ P) hP _ _).1 hlaw
  exact ⟨hX, hind, fun i ↦ (hmarg i).map_eq⟩

/-- The coordinates of a finite product `Measure.pi (fun _ ↦ P)` of a probability measure are
i.i.d. with law `P`. -/
theorem _root_.MeasureTheory.Measure.isIndependentIdenticallyDistributed_eval_pi [Fintype ι]
    (P : Measure E) [IsProbabilityMeasure P] :
    IsIndependentIdenticallyDistributed (Measure.pi fun _ : ι ↦ P) (fun i x ↦ x i) P :=
  (isIndependentIdenticallyDistributed_iff_map_eq_pi measurable_pi_apply).2 Measure.map_id

/-- The coordinates of an arbitrary product `Measure.infinitePi (fun _ ↦ P)` of a probability
measure are i.i.d. with law `P`. -/
theorem _root_.MeasureTheory.Measure.isIndependentIdenticallyDistributed_eval_infinitePi
    (P : Measure E) [IsProbabilityMeasure P] :
    IsIndependentIdenticallyDistributed (Measure.infinitePi fun _ : ι ↦ P) (fun i x ↦ x i) P :=
  ⟨fun i ↦ measurable_pi_apply i, Probability.iIndepFun_eval_infinitePi _,
    fun i ↦ Measure.infinitePi_map_eval _ i⟩

/-- The mean of each number of a family of independent numbers of law `ν` is the mean of `ν`. If
`ν` has no finite mean, both sides are `0` by the convention of the Bochner integral. -/
theorem _root_.MeasureTheory.Measure.integral_natCast_eval_infinitePi (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (i : ι) :
    ∫ ω : ι → ℕ, (ω i : ℝ) ∂Measure.infinitePi (fun _ : ι ↦ ν) = ∫ k, (k : ℝ) ∂ν :=
  ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ι)).hasLaw i).integral_comp
    (f := fun k : ℕ ↦ (k : ℝ)) .of_discrete

/-- The variance of each number of a family of independent numbers of law `ν` is the variance of
`ν`. If `ν` has no finite second moment, both sides are `0` by the convention of `variance`. -/
theorem _root_.MeasureTheory.Measure.variance_natCast_eval_infinitePi (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (i : ι) :
    Var[fun ω : ι → ℕ ↦ (ω i : ℝ); Measure.infinitePi fun _ : ι ↦ ν] =
      Var[fun k : ℕ ↦ (k : ℝ); ν] :=
  (measurePreserving_eval_infinitePi (fun _ : ι ↦ ν) i).variance_fun_comp .of_discrete

end TauCeti

universe w u

/-- A probability law with finite `Lᵖ` norm can be realized by independent `Lᵖ` classes.
If the index type fits in universe `w`, the sample space needs only the larger of `w` and
the universe of the values. -/
theorem MeasureTheory.Measure.exists_iIndepFun_Lp {E : Type u} [NormedAddCommGroup E]
    [MeasurableSpace E] {p : ℝ≥0∞} (ν : Measure E) [IsProbabilityMeasure ν]
    (ι : Type*) [Small.{w} ι] (hν : MemLp id p ν) :
    ∃ (Ω : Type (max u w)) (_ : MeasurableSpace Ω) (P : Measure Ω) (a : ι → Lp E p P),
      iIndepFun (fun i ↦ ⇑(a i)) P ∧ ∀ i, HasLaw (a i) ν P := by
  obtain ⟨Ω, _, P, X, -, hX, hi, -⟩ := exists_iid (Shrink.{w} ι) ν
  let e := equivShrink.{w} ι
  have hm (i : ι) : MemLp (X (e i)) p P := (hX _).memLp hν
  exact ⟨Ω, _, P, fun i ↦ (hm i).toLp,
    (hi.precomp e.injective).congr fun i ↦ (hm i).coeFn_toLp.symm,
    fun i ↦ (hX _).congr (hm i).coeFn_toLp⟩
