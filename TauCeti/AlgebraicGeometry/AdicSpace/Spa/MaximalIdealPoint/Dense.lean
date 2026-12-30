/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MaximalIdealPoint
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis

import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Valuation
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.ResidueField

/-!
# Density of the classical points in the adic spectrum of an affinoid algebra

Let `A` be a `K`-algebra topologically of finite type over a complete nonarchimedean field `K`.
Its maximal ideals give the classical points of `X = Spa (A, A°)`
(`TauCeti.ValuationSpectrum.maximalSpectrumToSpa`). This file shows that every nonempty rational
subset `R(T/s)` of `X` contains a classical point, and deduces that the classical points are
dense in `X`, since the rational subsets form a basis of its topology.

A point `v` of `R(T/s)` is a continuous valuation with `v(t) ≤ v(s) ≠ 0` for every `t ∈ T`.
Applying `TauCeti.Huber.IsTopologicallyFiniteType.rationalDomain_nonempty_of_isContinuous`
over `A / supp(v)` gives a classical point of the same rational subset whose maximal ideal
contains `supp(v)`. In particular the classical points are dense even within each zero locus.

Density in the topology of `X` is weaker than Huber's theorem that the classical points are dense
for the constructible topology, which also controls finite Boolean combinations of rational subsets
such as the complement of a rational subset. That theorem is not proved here.

## Main results

* `TauCeti.ValuationSpectrum.isRationalDomain_preimage_maximalSpectrumToSpa`: the classical trace
  of a rational open is a rational domain.
* `TauCeti.ValuationSpectrum.exists_maximalSpectrumToSpa_mem_rationalSubset`: every rational
  neighbourhood of `v` contains a classical point with maximal ideal containing `supp(v)`.
* `TauCeti.ValuationSpectrum.denseRange_maximalSpectrumToSpa`: the classical points are dense in
  `Spa (A, A°)`.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.3.
* R. Huber, *Continuous valuations*, Math. Z. 212 (1993), §4.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Example 7.58 and Theorem 7.35.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [Algebra K A]
  [ContinuousSMul K A]

/-- The classical trace of `R(T/s)` is the rational domain with the same inequalities. -/
theorem preimage_maximalSpectrumToSpa_rationalSubset
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {T : Finset A} {m : ℕ} {f : Fin m → A}
    (hf : Set.range f = (T : Set A)) (s : A) :
    maximalSpectrumToSpa K hA ⁻¹' (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring A) T s) =
      rationalDomain K s f := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, ← mem_spaBasicOpen,
    maximalSpectrumToSpa_mem_spaBasicOpen_iff, mem_rationalDomain]
  simp only [← Finset.mem_coe, ← hf, Set.forall_mem_range]

/-- The trace of an adic rational open on the maximal spectrum is a rational domain. -/
theorem isRationalDomain_preimage_maximalSpectrumToSpa
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {V : Set (spa (powerBoundedSubring A))}
    (hV : V ∈ spaRationalFamily (powerBoundedSubring A)) :
    IsRationalDomain K (maximalSpectrumToSpa K hA ⁻¹' V) := by
  have := hA.isTateRing
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hV
  rw [preimage_maximalSpectrumToSpa_rationalSubset hA (T := T) T.equivFin.symm.asEmbedding_range s]
  apply isRationalDomain_rationalDomain
  rw [Equiv.asEmbedding_range]
  exact eq_top_mono (Ideal.span_mono (Set.subset_insert s _)) (IsTateRing.eq_top_of_isOpen hT)

/-- **Every nonempty rational subset contains a classical point.** Given a point `v` of `R(T/s)`,
one can choose a classical point in the same subset with maximal ideal containing `supp(v)`. -/
theorem exists_maximalSpectrumToSpa_mem_rationalSubset
    (hA : IsTopologicallyFiniteType (algebraMap K A)) {T : Finset A} {s : A} {v : Spv A}
    (hv : v ∈ rationalSubset (powerBoundedSubring A) T s) :
    ∃ x : MaximalSpectrum A, v.supp ≤ x.asIdeal ∧ (maximalSpectrumToSpa K hA x).val ∈
      rationalSubset (powerBoundedSubring A) T s := by
  obtain ⟨hspa, hle, hs⟩ := (mem_rationalSubset_iff _ _ _ _).mp hv
  let π := Ideal.Quotient.mkₐ K v.supp
  let w := quotientLift v.supp (v := v) le_rfl
  have hcont := (isContinuous_def w).mp (((mem_spa_iff _ v).mp hspa).1.quotientLift v.supp le_rfl)
  have hcomp : comap (Ideal.Quotient.mk v.supp) w = v := comap_quotientLift _ _
  rw [← hcomp, comap_vle, map_zero, ← Ideal.Quotient.mkₐ_eq_mk K] at hs
  have hws : w.valuation (π s) ≠ 0 := fun h ↦ hs (by rw [← valuation_le_iff, map_zero]; exact h.le)
  let f := T.equivFin.symm.asEmbedding
  have hB : IsTopologicallyFiniteType (algebraMap K (A ⧸ v.supp)) := hA.quotientMk _
  obtain ⟨y, hy⟩ := hB.rationalDomain_nonempty_of_isContinuous (g := π s) (f := π ∘ f)
    hcont hws fun i ↦ by
      have ht := hle _ (T.equivFin.symm i).property
      rw [← hcomp, comap_vle, ← Ideal.Quotient.mkₐ_eq_mk K] at ht
      rw [Function.comp_apply, Equiv.asEmbedding_apply]
      exact (valuation_le_iff w _ _).mpr ht
  have hQ := ((isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom).quotient v.supp
  refine ⟨hQ.maximalSpectrumComap π y, ?_, ?_⟩
  · rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal]
    exact (Ideal.Quotient.mkₐ_ker K v.supp).ge.trans (Ideal.ker_le_comap _)
  · rw [← hQ.preimage_maximalSpectrumComap_rationalDomain π s f,
      ← preimage_maximalSpectrumToSpa_rationalSubset hA (T := T)
        T.equivFin.symm.asEmbedding_range s] at hy
    exact hy

/-- **The classical points are dense in `Spa (A, A°)`** for a `K`-algebra `A` topologically of
finite type: every nonempty open subset of the adic spectrum contains the classical point of a
maximal ideal of `A`. -/
theorem denseRange_maximalSpectrumToSpa (hA : IsTopologicallyFiniteType (algebraMap K A)) :
    DenseRange (maximalSpectrumToSpa K hA) := by
  have : IsTateRing A := hA.isTateRing
  refine (isTopologicalBasis_spaRationalFamily _).dense_iff.mpr fun U hU ⟨v, hv⟩ ↦ ?_
  obtain ⟨T, s, -, rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨x, -, hx⟩ := exists_maximalSpectrumToSpa_mem_rationalSubset hA hv
  exact ⟨_, hx, x, rfl⟩

end TauCeti.ValuationSpectrum
