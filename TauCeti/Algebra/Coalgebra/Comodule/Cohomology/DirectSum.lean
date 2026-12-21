/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum.Basic

/-!
# Cohomology of direct sums of comodules

`TauCeti.Comodule.Cohomology.isZero_cohomology_succ_directSum` proves that vanishing in
positive degree passes to direct sums. A cochain involves only finitely many summands.
-/

public section

open scoped TensorProduct DirectSum
open CategoryTheory

namespace TauCeti.Comodule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {H : Type v}

section DirectSum

variable [Semiring H] [Bialgebra R H] {ι : Type w}
variable {M : Type (max v w)} [AddCommGroup M] [Module R M] [Comodule R H M]
variable (N : ι → Type (max v w)) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  [∀ i, Comodule R H (N i)]

variable {N} in
/-- If the identity of `M` is locally a finite sum of endomorphisms that factor through the
comodules `N i`, then a Hochschild cochain of `M` is the sum of its components. -/
private theorem exists_sum_cochainsMap_eq (j : ∀ i, Hom R H (N i) M) (p : ∀ i, Hom R H M (N i))
    (h : ∀ m : M, ∃ s : Finset ι, ∀ t, s ⊆ t → ∑ i ∈ t, j i (p i m) = m) (n : ℕ)
    (c : hochschildCochains.{u, v, max v w} R H M n) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      ∑ i ∈ t, cochainsMap.{u, v, w} (j i) n (cochainsMap.{u, v, w} (p i) n c) = c := by
  classical
  induction n with
  | zero =>
    simp only [cochainsMap_zero, Hom.coe_toLinearMap]
    exact h c
  | succ n ih =>
    simp only [cochainsMap_succ]
    induction c using TensorProduct.inductionOn with
    | add c c' hc hc' =>
      obtain ⟨s, hs⟩ := hc
      obtain ⟨s', hs'⟩ := hc'
      refine ⟨s ∪ s', fun t ht ↦ ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]
    | tmul c x =>
      obtain ⟨s, hs⟩ := ih c
      refine ⟨s, fun t ht ↦ ?_⟩
      simp only [LinearMap.rTensor_tmul]
      rw [← TensorProduct.sum_tmul, hs t ht]

/-- The summands reconstruct an element once the finite sum includes its support. -/
private theorem exists_sum_directSumComponent [DecidableEq ι] :
    letI := directSum (R := R) (C := H) N
    ∀ m : ⨁ i, N i, ∃ s : Finset ι, ∀ t, s ⊆ t →
      ∑ i ∈ t, directSumLof (R := R) (C := H) N i
        (directSumComponent (R := R) (C := H) N i m) = m := by
  let := directSum (R := R) (C := H) N
  intro m
  classical
  refine ⟨m.support, fun t ht ↦ ?_⟩
  simp only [directSumComponent_apply, directSumLof_apply, DirectSum.lof_eq_of]
  refine Eq.trans (Finset.sum_subset ht ?_).symm (DirectSum.sum_support_of m)
  intro i _ hi
  rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

/-- **A direct sum of comodules without cohomology in degree `n + 1` has no cohomology in this
degree.** -/
theorem isZero_cohomology_succ_directSum [DecidableEq ι] (n : ℕ)
    (h : ∀ i, Limits.IsZero (cohomology.{u, v, w} R H (N i) (n + 1))) :
    letI := directSum (R := R) (C := H) N
    Limits.IsZero (cohomology.{u, v, w} R H (⨁ i, N i) (n + 1)) := by
  let := directSum (R := R) (C := H) N
  let p := directSumComponent (R := R) (C := H) N
  have hp := exists_sum_directSumComponent (R := R) (H := H) N
  refine (isZero_cohomology_succ_iff n).mpr fun z hz ↦ ?_
  obtain ⟨s, hs⟩ := exists_sum_cochainsMap_eq (directSumLof (R := R) (C := H) N) p hp (n + 1) z
  have hc (i : ι) : ∃ c : hochschildCochains.{u, v, max v w} R H (N i) n,
      hochschildDifferential R H (N i) n c = cochainsMap.{u, v, w} (p i) (n + 1) z := by
    refine (isZero_cohomology_succ_iff n).mp (h i) _ ?_
    rw [hochschildDifferential_cochainsMap_apply, hz, map_zero]
  choose c hc using hc
  refine ⟨∑ i ∈ s, cochainsMap.{u, v, w} (directSumLof (R := R) (C := H) N i) n (c i), ?_⟩
  rw [map_sum, ← hs s subset_rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hochschildDifferential_cochainsMap_apply, hc]

end DirectSum

end TauCeti.Comodule.Cohomology
