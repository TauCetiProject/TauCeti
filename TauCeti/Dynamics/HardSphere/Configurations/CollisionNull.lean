/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Basic

/-!
# Collision configurations have measure zero

When each position sphere of the contact radius is null, the contact constraint
between two different particle labels gives a null set in product phase space.
This supplies boundary nullity for the Euclidean hard-core configurations of Deng,
Hani and Ma, *Long time derivation of the Boltzmann equation from hard sphere dynamics*, (1.1).
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set

namespace MeasureTheory.Measure

variable {X V : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace V]

/-- The contact locus for two distinct particles is null when position spheres are null. -/
theorem pi_pairContact_eq_zero (μ : Measure X) (ν : Measure V)
    [SigmaFinite μ] [SigmaFinite ν] {ε : ℝ} (hSphere : ∀ x, μ (sphere x ε) = 0)
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν)
      {Z : Fin N → X × V | dist (Z i).1 (Z j).1 = ε} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X × V) i
    let s : Set ((X × V) × (Fin n → X × V)) := {p | dist p.1.1 (p.2 l).1 = ε}
    have hs : MeasurableSet s := by
      exact measurableSet_eq_fun
        ((measurable_fst.comp measurable_fst).dist
          (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))) measurable_const
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ.prod ν) i
    have hpre : e ⁻¹' s = {Z : Fin (n + 1) → X × V |
        dist (Z i).1 (Z (i.succAbove l)).1 = ε} := by
      ext Z
      simp only [e, s, mem_preimage, mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth]
    rw [← hpre, he.measure_preimage hs.nullMeasurableSet]
    apply measure_prod_null_of_ae_null hs
    apply Eventually.of_forall
    intro p
    have hslice : Prod.mk p ⁻¹' s =
        Function.eval l ⁻¹' (sphere p.1 ε ×ˢ (univ : Set V)) := by
      ext Z
      simp only [s, mem_preimage, mem_ofPred_eq, Function.eval, mem_prod, mem_sphere,
        mem_univ, and_true, dist_comm]
    simp only [Pi.zero_apply, hslice]
    apply pi_eval_preimage_null
    rw [Measure.prod_prod, hSphere, zero_mul]

/-- The union of all contact loci for finitely many particles is null. -/
theorem pi_anyContact_eq_zero (μ : Measure X) (ν : Measure V)
    [SigmaFinite μ] [SigmaFinite ν] {ε : ℝ} (hSphere : ∀ x, μ (sphere x ε) = 0)
    (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν)
      {Z : Fin N → X × V | ∃ i j : Fin N, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε} = 0 := by
  have he : {Z : Fin N → X × V | ∃ i j : Fin N, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε} =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j), {Z : Fin N → X × V | dist (Z i).1 (Z j).1 = ε} := by
    ext Z
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [he]
  exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ pi_pairContact_eq_zero μ ν hSphere hij

open TauCeti.HardSphere in
/-- Configurations with overlapping contacts are null under the sphere-null product law. -/
theorem pi_not_isContactMatching_eq_zero (μ : Measure X) (ν : Measure V)
    [SigmaFinite μ] [SigmaFinite ν] {ε : ℝ}
    (hSphere : ∀ x, μ (sphere x ε) = 0) (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν)
      {Z : Fin N → X × V | ¬ IsContactMatching ε Z} = 0 := by
  apply measure_mono_null _ (μ.pi_anyContact_eq_zero ν hSphere N)
  intro Z hZ
  by_contra h
  apply hZ
  exact isContactMatching_of_contactPairs_eq_empty (contactPairs_eq_empty_iff.mpr h)

end MeasureTheory.Measure

namespace TauCeti.HardSphere

/-- The configurations having any pair at a positive contact radius have zero Lebesgue volume
in Euclidean phase space. -/
theorem volume_anyContact_euclidean (d N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    volume {Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ∃ i j : Fin N, i ≠ j ∧ dist (Z i).1 (Z j).1 = ε} = 0 :=
  Measure.pi_anyContact_eq_zero volume volume
    (fun x ↦ addHaar_sphere_of_ne_zero volume x hε.ne') N

section Measurability

variable {X V : Type*} [PseudoMetricSpace X] {N : ℕ}

variable [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace V]

/-- The phases having a specified unordered contact pair form a measurable set. -/
theorem measurableSet_isContactPair (ε : ℝ) (i j : Fin N) :
    MeasurableSet {Z : Fin N → X × V | s(i, j) ∈ contactPairs ε Z} := by
  by_cases hne : i ≠ j
  · have hd : Measurable fun Z : Fin N → X × V ↦ dist (Z i).fst (Z j).fst :=
      ((measurable_pi_apply i).fst).dist (measurable_pi_apply j).fst
    simpa [mk_mem_contactPairs, hne] using measurableSet_eq_fun hd measurable_const
  · simp [mk_mem_contactPairs, hne]

/-- The phases whose contacts form a matching are measurable. -/
theorem measurableSet_isContactMatching (ε : ℝ) :
    MeasurableSet {Z : Fin N → X × V | IsContactMatching ε Z} := by
  have h (i j k : Fin N) : MeasurableSet {Z : Fin N → X × V |
      s(i, j) ∈ contactPairs ε Z → s(i, k) ∈ contactPairs ε Z → j = k} := by
    by_cases he : j = k
    · simp [he]
    · have hi := (measurableSet_isContactPair (X := X) (V := V) ε i j).inter
        (measurableSet_isContactPair (X := X) (V := V) ε i k)
      convert hi.compl using 1
      ext Z
      simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, he]
      tauto
  have hset : {Z : Fin N → X × V | IsContactMatching ε Z} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ k : Fin N, {Z | s(i, j) ∈ contactPairs ε Z →
        s(i, k) ∈ contactPairs ε Z → j = k} := by
    ext Z
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using
      (contactMatching_iff_partner_unique (Z := Z) (ε := ε))
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun k ↦ h i j k

end Measurability

end TauCeti.HardSphere
