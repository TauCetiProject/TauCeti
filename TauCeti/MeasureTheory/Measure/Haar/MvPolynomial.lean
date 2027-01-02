/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Polynomial zero sets for finite translation-invariant measures

A nonzero polynomial on a finite power of an infinite topological domain
vanishes on a null set for any finite translation-invariant Borel measure.
Start at a point of nonvanishing and free one coordinate at a time. On each
line with a nonzero restriction, all but finitely many distinct translates
avoid the zero set. This argument does not require a product measure.
-/

public section

open MeasureTheory Filter Set

namespace MeasureTheory.Measure

/-- A measurable set is null if a sequence of translates eventually
avoids it at almost every point. -/
theorem measure_eq_zero_of_ae_eventually_add_notMem {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd G] (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] (B : Set G) (hB : MeasurableSet B)
    (v : ℕ → G) (h : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, v n + z ∉ B) : μ B = 0 := by
  let A (n : ℕ) := (fun z : G => v n + z) ⁻¹' B
  let S (i : ℕ) := ⋃ n ≥ i, A n
  have m (i : ℕ) : MeasurableSet (S i) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      hB.preimage (measurable_const_add _)
  have a : Antitone S := fun _ _ hij =>
    iUnion_mono fun n => iUnion_mono' fun hj => ⟨hij.trans hj,Subset.rfl⟩
  have e : μ (⋂ i, S i) = 0 := by
    have E : ∀ᵐ z ∂μ, z ∉ ⋂ i, S i := by
      filter_upwards [h] with z hz
      obtain ⟨i,hi⟩ := eventually_atTop.1 hz
      intro hz'
      obtain ⟨n,hn⟩ := mem_iUnion.1 (mem_iInter.1 hz' i)
      obtain ⟨hn',hn''⟩ := mem_iUnion.1 hn
      exact hi n hn' hn''
    simpa only [not_not, ofPred_mem_eq] using ae_iff.1 E
  rw [a.measure_iInter (fun i => (m i).nullMeasurableSet) ⟨0,measure_ne_top μ _⟩] at e
  apply nonpos_iff_eq_zero.mp
  rw [←e]
  apply le_iInf
  intro i
  calc
    μ B = μ (A i) := (measure_preimage_add μ (v i) B).symm
    _ ≤ μ (S i) := measure_mono (subset_iUnion₂_of_subset i le_rfl Subset.rfl)

end MeasureTheory.Measure

namespace MvPolynomial

variable {R ι : Type*} [CommRing R] [IsDomain R] [Infinite R]

private def mixCoordinates [DecidableEq ι] (w : ι → R) (s : Finset ι) (z : ι → R) :
    ι → R := fun j => if j ∈ s then z j else w j

private theorem line_avoid [DecidableEq ι] (f : MvPolynomial ι R) (w : ι → R)
    (s : Finset ι) (i : ι) (hi : i ∉ s) (z : ι → R)
    (h : MvPolynomial.eval (mixCoordinates w s z) f ≠ 0) :
    ∀ᶠ n : ℕ in atTop, MvPolynomial.eval (mixCoordinates w (insert i s)
      ((fun j => if j=i then Infinite.natEmbedding R n else 0) + z)) f ≠ 0 := by
  let g (j : ι) : Polynomial R :=
    if j=i then Polynomial.X + Polynomial.C (z i) else Polynomial.C (mixCoordinates w s z j)
  let P := MvPolynomial.eval₂ Polynomial.C g f
  have E (x : R) :
      P.eval x = MvPolynomial.eval (fun j => (g j).eval x) f := by
    unfold P
    rw [MvPolynomial.polynomial_eval_eval₂,←MvPolynomial.eval₂_id]
    have H : (Polynomial.evalRingHom x).comp Polynomial.C=RingHom.id R := by
      ext1 u
      exact Polynomial.eval_C
    rw [H]
  have N : P≠0 := by
    intro hp
    have U := E (w i-z i)
    have B : (fun j => (g j).eval (w i-z i))=mixCoordinates w s z := by
      funext j
      by_cases hj : j=i
      · subst j; simp [g,mixCoordinates,hi]
      · simp [g,hj]
    rw [B,hp,Polynomial.eval_zero] at U
    exact h U.symm
  have I := (Infinite.natEmbedding R).injective
  have T := I.tendsto_cofinite.mono_left (atTop_le_cofinite (α:=ℕ))
  filter_upwards [T.eventually (Polynomial.eventually_eval_ne_zero_cofinite N)] with n hn
  rw [E] at hn
  have B : (fun j => (g j).eval (Infinite.natEmbedding R n)) =
      mixCoordinates w (insert i s)
        ((fun j => if j=i then Infinite.natEmbedding R n else 0) + z) := by
    funext j
    by_cases hj : j=i
    · subst j; simp [g,mixCoordinates]
    · simp [g,mixCoordinates,hj]
  rw [← B]
  exact hn

/-- A nonzero polynomial over an infinite topological integral domain is nonzero
almost everywhere for a finite translation-invariant Borel measure. -/
theorem ae_eval_ne_zero [Finite ι] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    [MeasurableSpace (ι → R)] [BorelSpace (ι → R)] (μ : Measure (ι → R))
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] (f : MvPolynomial ι R) (hf : f ≠ 0) :
    ∀ᵐ z ∂μ, MvPolynomial.eval z f ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w f ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.funext fun w => by rw [h, map_zero])
  have A (s : Finset ι) :
      ∀ᵐ z ∂μ, MvPolynomial.eval (mixCoordinates w s z) f ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      exact ae_of_all _ fun z => by
        rw [show mixCoordinates w ∅ z = w by funext j; simp [mixCoordinates]]
        exact hw
    | @insert i s hi ih =>
      let B := {z : (ι → R) | MvPolynomial.eval (mixCoordinates w (insert i s) z) f = 0}
      have C : Continuous (mixCoordinates w (insert i s)) := by
        apply continuous_pi
        intro j
        by_cases hj : j ∈ insert i s
        · simpa only [mixCoordinates,ite_eq_left hj] using
            (continuous_apply j : Continuous fun z : (ι → R) => z j)
        · simp only [mixCoordinates,ite_eq_right hj];exact continuous_const
      have M : MeasurableSet B :=
        (isClosed_eq ((MvPolynomial.continuous_eval f).comp C) continuous_const).measurableSet
      rw [ae_iff]
      simp only [ne_eq,not_not]
      apply Measure.measure_eq_zero_of_ae_eventually_add_notMem μ B M
        (fun n j => if j=i then Infinite.natEmbedding R n else 0)
      filter_upwards [ih] with z hz
      exact line_avoid f w s i hi z hz
  have U (z : ι → R) : mixCoordinates w Finset.univ z=z := by funext j; simp [mixCoordinates]
  simpa only [U] using A Finset.univ

end MvPolynomial
