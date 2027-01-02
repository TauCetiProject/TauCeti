/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.MeasureTheory.Measure.BooleanPartition
public import TauCeti.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Laws of random measures from evaluations

The law of a measurable random measure is determined by the joint laws of its evaluations
on finite families of measurable sets. The underlying measures need not be finite, locally
finite or integer-valued, and the two realizations may use different probability spaces.
Only one of the laws on the space of measures needs a finiteness assumption; the empty
finite-dimensional distribution forces their total masses to agree.

It suffices to test disjoint finite families: overlapping evaluations are sums of the
masses of the atoms of their finite Boolean partition. This form is useful for identifying
random measures specified by independent counts on disjoint sets. The same reduction shows that
a parametrized family of laws of random measures is measurable in its parameter when its joint
evaluation laws on disjoint finite families are.

We use Mathlib's evaluation measurable space on `Measure` and uniqueness of projective
limits, rather than imposing a topology on the configuration space. The corresponding
finite-evaluation argument for random probability measures is developed in
`TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext`; here infinite masses are retained.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 2 (distribution of a point process).
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- Finite laws on the space of measures are determined by their finite-dimensional
measurable-set evaluations. The empty family records the total mass of the law. -/
theorem ext_of_forall_finset_map_eval_eq {Q Q' : Measure (Measure X)}
    [IsFiniteMeasure Q]
    (h : ∀ I : Finset {A : Set X // MeasurableSet A},
      Q.map (fun μ (A : I) ↦ μ A.val.val) =
        Q'.map (fun μ (A : I) ↦ μ A.val.val)) : Q = Q' := by
  let e : Measure X → ({A : Set X // MeasurableSet A} → ℝ≥0∞) := fun μ A ↦ μ A.val
  have he : Measurable e := Measurable.of_eval fun A ↦ measurable_coe A.property
  have hmaps : Q.map e = Q'.map e := by
    apply IsProjectiveLimit.unique
      (P := fun I ↦ Q.map (fun μ (A : I) ↦ μ A.val.val))
    · intro I
      rw [map_map (Finset.measurable_restrict I) he]
      rfl
    · intro I
      rw [map_map (Finset.measurable_restrict I) he]
      exact (h I).symm
  have hgen : (inferInstance : MeasurableSpace (Measure X)) =
      MeasurableSpace.comap e inferInstance := measurableSpace_eq_comap_eval
  ext B hB
  have hB' : MeasurableSet[MeasurableSpace.comap e inferInstance] B := hgen ▸ hB
  obtain ⟨C, hC, rfl⟩ := hB'
  simpa only [map_apply he hC] using congrArg (fun R ↦ R C) hmaps

/-- To determine a finite law on measures, it suffices to know the joint evaluations on
pairwise disjoint finite families. Infinite masses in the configurations are allowed. -/
theorem ext_of_forall_map_eval_eq_of_pairwise_disjoint {Q Q' : Measure (Measure X)}
    [IsFiniteMeasure Q]
    (h : ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
      Pairwise (Disjoint on A) →
        Q.map (fun μ i ↦ μ (A i)) = Q'.map (fun μ i ↦ μ (A i))) : Q = Q' := by
  apply ext_of_forall_finset_map_eval_eq
  intro I
  obtain ⟨n, C, Φ, hC, hd, hΦ, hrecover⟩ :=
    exists_pairwise_disjoint_forall_eval_eq fun A : I ↦ A.val.property
  have hev : Measurable (fun μ : Measure X ↦ fun j ↦ μ (C j)) :=
    Measurable.of_eval fun j ↦ measurable_coe (hC j)
  have hmap := congrArg (fun R ↦ R.map Φ) (h n C hC hd)
  simpa only [map_map hΦ hev, Function.comp_def, hrecover] using hmap

/-- A family of finite laws on the space of measures depends measurably on its parameter as soon
as the joint laws of the evaluations on finite families of pairwise disjoint measurable sets do.
Infinite masses in the configurations are allowed. -/
theorem measurable_of_forall_map_eval_of_pairwise_disjoint {T : Type*} [MeasurableSpace T]
    {Q : T → Measure (Measure X)} [∀ t, IsFiniteMeasure (Q t)]
    (h : ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
      Pairwise (Disjoint on A) → Measurable fun t ↦ (Q t).map (fun μ i ↦ μ (A i))) :
    Measurable Q := by
  have hev {n : ℕ} {A : Fin n → Set X} (hA : ∀ i, MeasurableSet (A i)) :
      Measurable (fun μ : Measure X ↦ fun i ↦ μ (A i)) :=
    Measurable.of_eval fun i ↦ measurable_coe (hA i)
  -- The preimages of the measurable cylinders under the evaluation map form a π-system.
  refine Measurable.measure_of_isPiSystem ?_ (isPiSystem_measurableCylinders.comap
    fun (μ : Measure X) (A : {A : Set X // MeasurableSet A}) ↦ μ A.val) ?_ ?_
  · rw [measurableSpace_eq_comap_eval, ← generateFrom_measurableCylinders,
      MeasurableSpace.comap_generateFrom]
    rfl
  · rintro _ ⟨_, ht, rfl⟩
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).1 ht
    obtain ⟨n, C, Φ, hC, hd, hΦ, hrecover⟩ :=
      exists_pairwise_disjoint_forall_eval_eq fun A : I ↦ A.val.property
    refine (congrArg Measurable (funext fun t ↦ ?_)).mpr
      ((measurable_coe (hΦ hE)).comp (h n C hC hd))
    rw [Function.comp_apply, map_apply (hev hC) (hΦ hE), cylinder, ← preimage_comp,
      ← preimage_comp]
    exact congrArg (fun e ↦ Q t (e ⁻¹' E)) (funext hrecover).symm
  · -- The empty family records the total mass.
    refine (congrArg Measurable (funext fun t ↦ ?_)).mpr
      ((measurable_coe .univ).comp (h 0 Fin.elim0 (fun i ↦ i.elim0) fun i ↦ i.elim0))
    rw [Function.comp_apply, map_apply (hev fun i ↦ i.elim0) .univ, preimage_univ]

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {N : Ω → Measure X} {N' : Ω' → Measure X}

/-- Equality in law of random measures is equivalent to equality of all finite-dimensional
measurable-set evaluation laws, even on different sample spaces. -/
theorem map_eq_iff_forall_finset_map_eval_eq [IsFiniteMeasure P]
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P') :
    P.map N = P'.map N' ↔
      ∀ I : Finset {A : Set X // MeasurableSet A},
        P.map (fun ω (A : I) ↦ N ω A.val.val) =
          P'.map (fun ω (A : I) ↦ N' ω A.val.val) := by
  have hm (I : Finset {A : Set X // MeasurableSet A}) :
      Measurable (fun μ : Measure X ↦ fun A : I ↦ μ A.val.val) :=
    Measurable.of_eval fun A ↦ measurable_coe A.val.property
  constructor
  · intro h I
    simpa only [AEMeasurable.map_map_of_aemeasurable (hm I).aemeasurable hN,
      AEMeasurable.map_map_of_aemeasurable (hm I).aemeasurable hN', Function.comp_def]
      using congrArg (fun Q ↦ Q.map (fun μ (A : I) ↦ μ A.val.val)) h
  · intro h
    apply ext_of_forall_finset_map_eval_eq
    intro I
    simpa only [AEMeasurable.map_map_of_aemeasurable (hm I).aemeasurable hN,
      AEMeasurable.map_map_of_aemeasurable (hm I).aemeasurable hN', Function.comp_def] using h I

/-- Equality in law of random measures can be checked on disjoint finite families of
measurable sets. This identifies laws, not almost-sure equality of the realizations. -/
theorem map_eq_iff_forall_map_eval_eq_of_pairwise_disjoint [IsFiniteMeasure P]
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P') :
    P.map N = P'.map N' ↔
      ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
        Pairwise (Disjoint on A) →
          P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i)) := by
  constructor
  · intro h n A hA _
    have hm : Measurable (fun μ : Measure X ↦ fun i ↦ μ (A i)) :=
      Measurable.of_eval fun i ↦ measurable_coe (hA i)
    simpa only [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hN,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hN', Function.comp_def]
      using congrArg (fun Q ↦ Q.map (fun μ i ↦ μ (A i))) h
  · intro h
    apply ext_of_forall_map_eval_eq_of_pairwise_disjoint
    intro n A hA hd
    have hm : Measurable (fun μ : Measure X ↦ fun i ↦ μ (A i)) :=
      Measurable.of_eval fun i ↦ measurable_coe (hA i)
    simpa only [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hN,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hN', Function.comp_def] using h n A hA hd

end MeasureTheory.Measure
