/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.Submodule.DirectSum

/-!
# Inner conjugacy in a direct sum of Lie ideals

A finite internal direct sum of Lie ideals admits independent inner actions on its summands.
Thus simultaneous inner conjugacy of a family of elements can be tested one ideal at a time.
For an `sl₂` triple in a semisimple Lie algebra this lets one use a different test module on
each simple ideal, pulled back along the Lie algebra projection. Even isomorphic ideals retain
their separate labels.

The argument uses the generators of `TauCeti.intLieAlgebra`. An ad-nilpotent element of an
ideal is still ad-nilpotent in the ambient algebra, and its exponential acts trivially on the
other ideals.
-/

public section

open TauCeti LieAlgebra LinearMap.GeneralLinearGroup

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable [LieAlgebra ℚ L]

variable {ι : Type*} [DecidableEq ι] {I : ι → LieIdeal R L} [∀ i, LieAlgebra ℚ (I i)]

/-- For pairwise disjoint Lie ideals, one ambient inner automorphism realizes the prescribed
actions on a finite set of indices and fixes all remaining ideals pointwise. -/
theorem LieIdeal.exists_mem_intLieAlgebra_finset
    (hd : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (u : ∀ i, intLieAlgebra R (I i)) (s : Finset ι) :
    ∃ g ∈ intLieAlgebra R L, ∀ i (x : I i),
      g • (x : L) = if i ∈ s then (↑((u i).val • x) : L) else (x : L) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun i x ↦ by simp⟩
  | @insert j s hj ih =>
    obtain ⟨g, hg, hgx⟩ := ih
    obtain ⟨k, hk, hkj, hfix⟩ := (I j).exists_mem_intLieAlgebra_extension (u j).property
    refine ⟨g * k, mul_mem hg hk, fun i x ↦ ?_⟩
    rw [mul_smul]
    by_cases hij : i = j
    · subst i
      rw [hkj, hgx, ite_eq_right hj, ite_eq_left (Finset.mem_insert_self ..)]
    · have hkx := hfix x fun y ↦ LieIdeal.lie_eq_zero_of_disjoint
        (hd (Ne.symm hij)) y.property x.property
      simp only [hkx, hgx, Finset.mem_insert, hij, false_or]

namespace DirectSum.IsInternal

variable (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule)

/-- Independent inner actions on finitely many ideal summands are realized by one inner
automorphism of the ambient Lie algebra. -/
theorem exists_mem_intLieAlgebra_of_components [Finite ι] (u : ∀ i, intLieAlgebra R (I i)) :
    ∃ g ∈ intLieAlgebra R L, ∀ i (x : L),
      h.lieIdealProjection i (g • x) = (u i).val • h.lieIdealProjection i x := by
  let := Fintype.ofFinite ι
  obtain ⟨g, hg, hgx⟩ := LieIdeal.exists_mem_intLieAlgebra_finset
    (fun _ _ hij ↦ h.lieSubmodule_disjoint hij) u Finset.univ
  simp only [Finset.mem_univ, ite_true] at hgx
  refine ⟨g, hg, fun i x ↦ ?_⟩
  obtain ⟨v, _, hv⟩ := (h.lieIdealProjection i).exists_mem_intLieAlgebra_of_surjective
    (h.lieIdealProjection_surjective i) hg
  rw [hv]
  simpa only [hgx, lieIdealProjection_apply_coe] using (hv ↑(h.lieIdealProjection i x)).symm

/-- Two families are simultaneously inner-conjugate exactly when their projections to
each ideal are simultaneously inner-conjugate. Taking a family of three elements tests
conjugacy of triples, with the same conjugator for all three entries in each factor. -/
theorem exists_mem_intLieAlgebra_smul_eq_iff [Finite ι] {α : Type*} (x y : α → L) :
    (∃ g ∈ intLieAlgebra R L, ∀ a, g • x a = y a) ↔
      ∀ i, ∃ u ∈ intLieAlgebra R (I i), ∀ a,
        u • h.lieIdealProjection i (x a) = h.lieIdealProjection i (y a) := by
  constructor
  · rintro ⟨g, hg, hxy⟩ i
    obtain ⟨u, hu, he⟩ := (h.lieIdealProjection i).exists_mem_intLieAlgebra_of_surjective
      (h.lieIdealProjection_surjective i) hg
    exact ⟨u, hu, fun a ↦ by rw [← he, hxy]⟩
  · intro hc
    choose u hu hxy using hc
    obtain ⟨g, hg, he⟩ := h.exists_mem_intLieAlgebra_of_components fun i ↦ ⟨u i, hu i⟩
    refine ⟨g, hg, fun a ↦ ?_⟩
    let := Fintype.ofFinite ι
    rw [← h.sum_lieModuleProjection_apply (g • x a), ← h.sum_lieModuleProjection_apply (y a)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [coe_lieIdealProjection_apply] using
      congrArg Subtype.val ((he i (x a)).trans (hxy i a))

end DirectSum.IsInternal
