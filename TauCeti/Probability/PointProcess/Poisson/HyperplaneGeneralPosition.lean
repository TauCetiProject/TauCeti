/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Hyperplane
import TauCeti.Probability.PointProcess.Poisson.TupleNullSet

/-!
# General position of the hyperplanes of a Poisson hyperplane process

Let `N` be a Poisson random measure on the parameters `(u, τ) ∈ E × ℝ` of the hyperplanes
`{x | ⟪x, u⟫ = τ}`, with intensity measure `γ (φ ⊗ λ)` for a σ-finite measure `φ` on `E`. Almost
surely the hyperplanes of the atoms of `N` are in general position: if finitely many distinct atoms
give hyperplanes with a common point, then their normals `u` are linearly independent. In dimension
`d`, more than `d` of the hyperplanes then have no common point.

Nothing is assumed on `φ`: it may have atoms, so that many hyperplanes are parallel, and it may be
concentrated on a subspace. Only the offsets `τ` matter, whose law has no atoms.

The proof has two parts. If the normals of the parameters `p 0, …, p m` are dependent and the
hyperplanes have a common point `x`, then the vectors `p i = (u i, ⟪x, u i⟫)` of `E × ℝ` are
dependent too. When the normals of `p 1, …, p m` are independent, this determines the offset of
`p 0` from its normal and from `p 1, …, p m`. So the exceptional tuples form a null set for the
product of `m + 1` copies of the intensity measure. The second part is that almost surely no tuple
of distinct atoms of a Poisson random measure lies in a given null set of tuples
(`TauCeti.Probability.IsPoissonRandomMeasure.ae_notMem_of_pi_eq_zero`).

## Main results

* `TauCeti.poissonHyperplane_linearIndependent`: almost surely, distinct atoms whose hyperplanes
  have a common point have linearly independent normals.
* `TauCeti.poissonHyperplane_iInter_eq_empty`: in dimension `d`, almost surely more than `d`
  distinct atoms give hyperplanes without a common point.
* `TauCeti.poissonHyperplane_generalPosition`: both statements together.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, p. 484 (general
  position) and Theorem 10.3.2, pp. 486–487.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped RealInnerProductSpace

namespace TauCeti

open Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If hyperplanes with linearly dependent normals have a common point, then their parameters are
linearly dependent in `E × ℝ`. -/
private theorem linearIndependent_fst_of_mem {ι : Type*} {p : ι → E × ℝ} {x : E}
    (hx : ∀ i, x ∈ hyperplane (p i)) (h : LinearIndependent ℝ p) :
    LinearIndependent ℝ fun i ↦ (p i).1 := by
  refine LinearIndependent.of_comp (LinearMap.id.prod (innerₗ E x)) ?_
  convert h using 1
  ext i
  · simp
  · simpa using hx i

/-- When the normals of `q` are linearly independent, at most one offset `τ` makes `(u, τ)`
together with `q` linearly dependent in `E × ℝ`. -/
private theorem subsingleton_setOf_not_linearIndependent_cons {m : ℕ} {q : Fin m → E × ℝ}
    (hq : LinearIndependent ℝ fun i ↦ (q i).1) (u : E) :
    {τ : ℝ | ¬ LinearIndependent ℝ (Fin.cons (u, τ) q : Fin (m + 1) → E × ℝ)}.Subsingleton := by
  have hq' : LinearIndependent ℝ q := LinearIndependent.of_comp (LinearMap.fst ℝ E ℝ) hq
  intro s hs t ht
  simp only [mem_ofPred_eq, linearIndependent_finCons, hq', true_and, not_not] at hs ht
  -- The difference `(0, s - t)` is in the span of `q`, on which the first projection is injective.
  have hd := Submodule.sub_mem _ hs ht
  rw [Submodule.mem_span_range_iff_exists_fun] at hd
  obtain ⟨c, hc⟩ := hd
  have hc0 : ∀ i, c i = 0 := by
    refine Fintype.linearIndependent_iff.1 hq c ?_
    simpa [Prod.fst_sum] using congrArg Prod.fst hc
  have := congrArg Prod.snd hc
  simp only [hc0, zero_smul, Finset.sum_const_zero, Prod.snd_zero, Prod.snd_sub] at this
  exact sub_eq_zero.1 this.symm

variable (E) in
/-- The exceptional tuples of parameters: they are linearly dependent in `E × ℝ`, while the normals
of all parameters but the first are linearly independent. -/
private def exceptionalTuples (m : ℕ) : Set (Fin (m + 1) → E × ℝ) :=
  {p | LinearIndependent ℝ (fun i ↦ (Fin.tail p i).1) ∧ ¬ LinearIndependent ℝ p}

/-- Membership of a tuple with a given first entry in the exceptional tuples. -/
private theorem cons_mem_exceptionalTuples {m : ℕ} {a : E × ℝ} {q : Fin m → E × ℝ} :
    Fin.cons a q ∈ exceptionalTuples E m ↔ LinearIndependent ℝ (fun i ↦ (q i).1) ∧
      ¬ LinearIndependent ℝ (Fin.cons a q : Fin (m + 1) → E × ℝ) :=
  Iff.rfl

variable [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {γ : ℝ} {φ : Measure E} [SigmaFinite φ]

omit [SigmaFinite φ] in
/-- The exceptional tuples form a measurable set. -/
private theorem measurableSet_exceptionalTuples (m : ℕ) :
    MeasurableSet (exceptionalTuples E m) := by
  refine MeasurableSet.inter
    (s₁ := {p : Fin (m + 1) → E × ℝ | LinearIndependent ℝ fun i ↦ (Fin.tail p i).1})
    (IsOpen.measurableSet ?_) isOpen_setOfPred_linearIndependent.measurableSet.compl
  exact isOpen_setOfPred_linearIndependent.preimage (f := fun (p : Fin (m + 1) → E × ℝ) i ↦
    (Fin.tail p i).1) (by unfold Fin.tail; fun_prop)

/-- The exceptional tuples are null for the power of the intensity measure. -/
private theorem pi_hyperplaneIntensity_exceptionalTuples (m : ℕ) :
    Measure.pi (fun _ : Fin (m + 1) ↦ hyperplaneIntensity γ φ) (exceptionalTuples E m) = 0 := by
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ hyperplaneIntensity γ φ)
    0).symm
  have hA := measurableSet_exceptionalTuples (E := E) m
  rw [← he.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm (he.measurable hA)]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun q ↦ ?_)
  -- For fixed `q` and a fixed first normal `u`, there is at most one exceptional offset.
  have hs := measurable_prodMk_right (y := q) (he.measurable hA)
  dsimp only [Pi.zero_apply]
  rw [hyperplaneIntensity_def, smul_apply,
    Measure.measure_prod_null_of_ae_null hs (.of_forall fun u ↦ ?_), smul_zero]
  have hcons (τ : ℝ) : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E × ℝ) 0).symm
      ((u, τ), q) = Fin.cons (u, τ) q := Fin.insertNth_zero' _ _
  refine Subsingleton.measure_zero (fun s hs t ht ↦ ?_) volume
  simp only [mem_preimage, hcons, cons_mem_exceptionalTuples] at hs ht
  exact subsingleton_setOf_not_linearIndependent_cons hs.1 u hs.2 ht.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (E × ℝ)}

/-- **Hyperplanes with a common point have independent normals.** Let `N` be a Poisson random
measure with intensity `γ (φ ⊗ λ)`, for a σ-finite `φ`. Almost surely, whenever the hyperplanes of
finitely many distinct atoms of `N` have a common point, their normals are linearly independent. -/
theorem poissonHyperplane_linearIndependent
    (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ)) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ) (p : Fin m → E × ℝ), Injective p →
      (∀ i, p i ∈ (N ω).positiveSingletons) → (⋂ i, hyperplane (p i)).Nonempty →
        LinearIndependent ℝ fun i ↦ (p i).1 := by
  filter_upwards [ae_all_iff.2 fun m ↦ hN.ae_notMem_of_pi_eq_zero
    (pi_hyperplaneIntensity_exceptionalTuples m)] with ω hω m
  -- By induction the normals of all the atoms but the first are independent.
  induction m with
  | zero => exact fun p _ _ _ ↦ linearIndependent_empty_type
  | succ m ih =>
    rintro p hp hatom ⟨x, hx⟩
    rw [mem_iInter] at hx
    have htail := ih (Fin.tail p) (hp.comp (Fin.succ_injective m)) (fun i ↦ hatom i.succ)
      ⟨x, mem_iInter.2 fun i ↦ hx i.succ⟩
    by_contra hdep
    exact hω m p hp hatom ⟨htail, fun h ↦ hdep (linearIndependent_fst_of_mem hx h)⟩

/-- **More than `d` hyperplanes have no common point.** In dimension `d`, almost surely the
hyperplanes of more than `d` distinct atoms of a Poisson hyperplane process have no common
point. -/
theorem poissonHyperplane_iInter_eq_empty [FiniteDimensional ℝ E]
    (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ)) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ) (p : Fin m → E × ℝ), Injective p →
      (∀ i, p i ∈ (N ω).positiveSingletons) → Module.finrank ℝ E < m →
        ⋂ i, hyperplane (p i) = ∅ := by
  filter_upwards [poissonHyperplane_linearIndependent hN] with ω hω m p hp hatom hm
  by_contra hne
  have := (hω m p hp hatom (ne_empty_iff_nonempty.1 hne)).fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact absurd hm this.not_gt

/-- **General position** (Schneider–Weil, Theorem 10.3.2): almost surely, the hyperplanes of any
`m` distinct atoms of a Poisson hyperplane process in dimension `d` have empty intersection or
linearly independent normals if `m ≤ d`, and empty intersection if `m > d`. -/
theorem poissonHyperplane_generalPosition [FiniteDimensional ℝ E]
    (hN : IsPoissonRandomMeasure P N (hyperplaneIntensity γ φ)) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ) (p : Fin m → E × ℝ), Injective p →
      (∀ i, p i ∈ (N ω).positiveSingletons) →
        (m ≤ Module.finrank ℝ E →
          ⋂ i, hyperplane (p i) = ∅ ∨ LinearIndependent ℝ fun i ↦ (p i).1) ∧
        (Module.finrank ℝ E < m → ⋂ i, hyperplane (p i) = ∅) := by
  filter_upwards [poissonHyperplane_linearIndependent hN, poissonHyperplane_iInter_eq_empty hN]
    with ω hω hω' m p hp hatom
  exact ⟨fun _ ↦ (eq_empty_or_nonempty _).imp_right (hω m p hp hatom), hω' m p hp hatom⟩

end TauCeti
