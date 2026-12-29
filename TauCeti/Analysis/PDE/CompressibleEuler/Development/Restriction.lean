/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast

/-!
# Past-closed truncations of developments of the compressible Euler equations

A development `(D, U)` of initial data restricts to a development on each smaller domain which
contains the causal pasts of its points. In particular its part before a given time is a development
of the same data.

## Main results

* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.restrict`: restriction of a development
  to a past-closed domain.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.inter_fst_lt`: truncation in time.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: developments of initial data.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

namespace IsDevelopment

/-- **Past-closed truncation.** A development restricts to a development on each `Λ`-invariant
half-space domain `D' ⊆ D` which contains the causal pasts of its points; the data are restricted to
the initial slice of `D'`. -/
theorem restrict (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {D' : Set (ℝ × EuclideanSpace ℝ (Fin n))} {S' : Set (EuclideanSpace ℝ (Fin n))}
    (hD' : IsHalfSpaceDomain t₀ D') (hΛ : ∀ l ∈ Λ, ∀ q ∈ D', (q.1, q.2 + l) ∈ D')
    (hS' : D' ∩ {t₀} ×ˢ univ = {t₀} ×ˢ S') (hsub : D' ⊆ D)
    (hpast : ∀ q ∈ D', causalPast (e.acousticalCone U) D q ⊆ D') :
    e.IsDevelopment t₀ Λ S' Ubar D' U where
  isHalfSpaceDomain := hD'
  add_mem := hΛ
  inter_initialSlice := hS'
  isSolution := h.isSolution.mono hD'.uniqueDiffOn hsub
  apply_add l hl q hq := h.apply_add l hl q (hsub hq)
  apply_initial x hx := by
    have hx' : (t₀, x) ∈ D' ∩ {t₀} ×ˢ univ := hS' ▸ ⟨rfl, hx⟩
    exact h.apply_initial x (h.mem_initial_iff.1 (hsub hx'.1))
  futureDomainOfDependence_eq := by
    refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
    have hp' := futureDomainOfDependence_inter_subset hsub hpast
      ⟨h.mem_futureDomainOfDependence (hsub hp), hp⟩
    refine CompressibleEuler.mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
    obtain ⟨t, ht, htS, htD'⟩ :=
      (CompressibleEuler.mem_futureDomainOfDependence.1 hp').2 J x hx hinext
    exact ⟨t, ht, hS' ▸ ⟨htD', htS.1, mem_univ _⟩⟩

/-- **Truncation in time.** The part of a development before a time `T > t₀` is a development of the
same data. For `T ≤ t₀` this part is empty, and it is a development only of the empty data. -/
theorem inter_fst_lt (h : e.IsDevelopment t₀ Λ S Ubar D U) {T : ℝ} (hT : t₀ < T) :
    e.IsDevelopment t₀ Λ S Ubar (D ∩ {q | q.1 < T}) U := by
  refine h.restrict (h.isHalfSpaceDomain.inter_isOpen (isOpen_lt continuous_fst continuous_const))
    (fun l hl q hq ↦ ⟨h.add_mem l hl q hq.1, hq.2⟩) ?_ inter_subset_left
    fun q hq r hr ↦ ⟨CompressibleEuler.causalPast_subset hr,
      (fst_le_of_mem_causalPast hr).trans_lt hq.2⟩
  rw [← h.inter_initialSlice]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_univ, and_true]
  exact ⟨fun hq ↦ ⟨hq.1.1, hq.2⟩, fun hq ↦ ⟨⟨hq.1, hq.2 ▸ hT⟩, hq.2⟩⟩

end IsDevelopment

end TauCeti.CompressibleEuler.EquationOfState
