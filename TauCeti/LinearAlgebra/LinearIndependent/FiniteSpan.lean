/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Families with multiples in a finitely generated submodule

Over an integral domain `R`, an infinite family of vectors each of which has a nonzero multiple
in the span of one finite set `s` is linearly dependent: a single nonzero scalar `r` carries
`s.card + 1` of the vectors into that span, and multiplying by `r` keeps them independent if
they were, which the rank bound for the span of `s` forbids. This is the linear algebra behind
finite-rank characterizations of power series, such as D-finite and Mahler series, whose
derivatives or iterated expansions span a finite-dimensional space over the rational functions.

## Main results

* `TauCeti.not_linearIndependent_of_forall_exists_smul_mem_span`: an infinite family whose members
  have nonzero multiples in the span of a finite set is not linearly independent.
-/

public section

namespace TauCeti

/-- Over an integral domain, an infinite family each of whose members has a nonzero multiple in
the span of one finite set is linearly dependent. -/
theorem not_linearIndependent_of_forall_exists_smul_mem_span {ι R M : Type*} [Infinite ι]
    [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] (s : Finset M) {v : ι → M}
    (h : ∀ i, ∃ r : R, r ≠ 0 ∧ r • v i ∈ Submodule.span R (s : Set M)) :
    ¬LinearIndependent R v := by
  classical
  intro hli
  let e : Fin (s.card + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  obtain ⟨r, hr0, hr⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem _
    (Finset.univ.map e) fun i _ ↦ h i
  -- The `s.card + 1` vectors `r • v (e j)` are independent and lie in the span of `s`.
  have hli' : LinearIndependent R fun j ↦ r • v (e j) :=
    (hli.comp _ e.injective).smul_of_isRightRegular
      (w := fun _ ↦ r) fun _ ↦ (isRegular_iff_ne_zero.mpr hr0).right
  have := linearIndependent_le_span' _ hli' (s : Set M) (by
    rintro _ ⟨j, rfl⟩
    exact hr _ (Finset.mem_map_of_mem e (Finset.mem_univ j)))
  -- This reads `s.card + 1 ≤ s.card`.
  simp at this

end TauCeti
