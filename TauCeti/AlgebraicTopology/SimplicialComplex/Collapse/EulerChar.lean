/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Data.Finset.Grade

/-!
# Collapse preserves the Euler characteristic

An elementary collapse deletes a free pair `σ ⋖ τ`: two faces whose numbers of vertices differ by
one, so their contributions `(-1) ^ dim σ` and `(-1) ^ dim τ` to the Euler characteristic cancel.
Hence collapses preserve `PreAbstractSimplicialComplex.eulerChar`, and a collapsible complex has
Euler characteristic `1`. No finiteness is assumed: under an elementary collapse, if the source
has infinitely many faces then so does the target, and both Euler characteristics are the
`finsum` junk value `0`. In particular, an Euler characteristic other than `1` obstructs
collapsibility.

## Main results

* `PreAbstractSimplicialComplex.ElementaryCollapsesTo.eulerChar_eq`: an elementary collapse
  preserves the Euler characteristic.
* `PreAbstractSimplicialComplex.CollapsesTo.eulerChar_eq`: so does a collapse sequence.
* `PreAbstractSimplicialComplex.Collapsible.eulerChar_eq_one`: a collapsible complex has Euler
  characteristic `1`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Definition 3.18, p. 45 (Euler
  characteristic as the alternating count of simplices) and Definition 6.13, p. 94 (elementary
  collapse: removing a maximal simplex together with a codimension-one face lying in no other
  maximal simplex).
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι}

/-- An elementary collapse preserves the Euler characteristic: the deleted free pair `σ ⋖ τ`
contributes `(-1) ^ (#σ + 1) + (-1) ^ (#σ + 2) = 0`. If the complexes have infinitely many
faces, both Euler characteristics are the `finsum` junk value `0`. -/
theorem ElementaryCollapsesTo.eulerChar_eq (h : ElementaryCollapsesTo K L) :
    L.eulerChar = K.eulerChar := by
  obtain ⟨σ, τ, hfree, hfaces⟩ := h.exists_pair_faces
  have hpair : ({σ, τ} : Set (Finset ι)) ⊆ K.faces := by
    rw [Set.pair_subset_iff]
    exact ⟨hfree.lower_mem, hfree.upper_mem⟩
  have hcard : τ.card = σ.card + 1 :=
    (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset hfree.covBy)).symm
  have hzero : (∑ᶠ ω ∈ ({σ, τ} : Set (Finset ι)), (-1 : ℤ) ^ (ω.card + 1)) = 0 := by
    rw [finsum_mem_pair hfree.lower_ssubset_upper.ne, hcard]
    ring
  by_cases hK : K.faces.Finite
  · rw [eulerChar_def, eulerChar_def, hfaces]
    simpa only [hzero, zero_add] using
      (finsum_mem_add_sdiff (f := fun ω : Finset ι ↦ (-1 : ℤ) ^ (ω.card + 1)) hpair hK)
  · have hL : L.faces.Infinite := hfaces ▸ Set.Infinite.sdiff hK (Set.toFinite _)
    have hsupp : Function.support (fun ω : Finset ι ↦ (-1 : ℤ) ^ (ω.card + 1)) = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by simp
    rw [eulerChar_def, eulerChar_def,
      finsum_mem_eq_zero_of_infinite (s := L.faces) (by rwa [hsupp, Set.inter_univ]),
      finsum_mem_eq_zero_of_infinite (s := K.faces) (by rwa [hsupp, Set.inter_univ])]

/-- A collapse sequence preserves the Euler characteristic. At every infinite-face step, both
Euler characteristics are the `finsum` junk value `0`. -/
theorem CollapsesTo.eulerChar_eq (h : CollapsesTo K L) : L.eulerChar = K.eulerChar :=
  h.property_of_elementaryCollapsesTo (p := fun B => B.eulerChar = K.eulerChar)
    (fun _ _ hAB hA => hAB.eulerChar_eq.trans hA) rfl

/-- A collapsible complex has Euler characteristic `1`. -/
theorem Collapsible.eulerChar_eq_one (h : Collapsible K) : K.eulerChar = 1 := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  rw [← hv.eulerChar_eq, eulerChar_def]
  have hfaces : (PreAbstractSimplicialComplex.point v).faces = {{v}} := by
    ext σ
    rw [mem_faces, mem_point, Set.mem_singleton_iff]
  rw [hfaces, finsum_mem_singleton]
  simp

end PreAbstractSimplicialComplex
