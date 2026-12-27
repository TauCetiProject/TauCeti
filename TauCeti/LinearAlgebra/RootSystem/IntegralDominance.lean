/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Dominant elements of an integral character lattice

For a finite reduced crystallographic root pairing over `ℤ`, every element of the weight
module is a difference of two dominant elements. Indeed, adding a sufficiently large
nonnegative multiple of the sum of the positive roots makes all simple-coroot pairings
nonnegative: that sum pairs to two with every simple coroot.

Consequently the dominant elements span the whole module over `ℤ`. If the module is finitely
generated, a finite set of dominant elements already spans it. Applied to the actual character
lattice of a reductive root datum, this supplies highest weights for a finite collection of
highest-weight modules whose combined weights generate that lattice. It does not construct
those modules or their integral forms.

The same shift goes up in integral root dominance `RootPairing.rootLE`. So the dominant elements of
each class modulo the root lattice form a nonempty set that is directed for this order, and every
element of the class lies below one of them. Applied to `P.flip` and `b.flip`, these are the
dominant coweights in one class modulo the coroot lattice, which index the Schubert varieties in one
component of an affine Grassmannian.

The results on differences of dominant weights and on generators hold over every ordered coefficient
ring. Those on natural multiples of the shift and on integral root dominance need an Archimedean
ring, such as `ℤ` or `ℝ`.

No root-spanning hypothesis is needed: central character directions are retained, and the
result also applies to a root-free datum. In particular the weight module
is not replaced by the root lattice or the abstract full weight lattice.

## Main results

* `RootPairing.exists_add_nsmul_twoWeylVector_mem_dominantChamber`: a sufficiently large shift
  by the sum of positive roots is dominant.
* `RootPairing.exists_mem_dominantChamber_sub_eq`: every weight is a difference of dominant
  weights.
* `RootPairing.span_dominantChamber_eq_top`: dominant weights generate the weight module.
* `RootPairing.exists_finset_dominantChamber_span_eq_top`: finitely many dominant weights
  generate a finitely generated weight module.
* `RootPairing.exists_mem_dominantChamber_rootLE`: every weight lies below a dominant one.
* `RootPairing.exists_mem_dominantChamber_rootLE_and_rootLE_iff`: two weights have a common
  dominant upper bound exactly when they differ by an element of the root lattice.
* `RootPairing.directedOn_rootLE_setOf_mem_dominantChamber_mk_eq`: the dominant weights in one class
  modulo the root lattice are directed for integral root dominance.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §13.3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1 (integral highest-weight modules).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition III.3.6 (the exhaustion of a component of the affine Grassmannian).
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
  [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Every weight is a difference of two dominant weights in the same module, even when roots do not
span the module. -/
theorem exists_mem_dominantChamber_sub_eq (x : M) :
    ∃ μ ∈ dominantChamber P b, ∃ ν ∈ dominantChamber P b, μ - ν = x := by
  -- Shift by the multiple `c` of the sum of the positive roots, for `c` at least every
  -- `|⟨x, αᵢ^∨⟩|`.
  let c : R := ∑ i ∈ b.support, |P.coroot' i x|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨x + c • twoWeylVector P b, (mem_dominantChamber P b _).mpr fun i hi ↦ ?_,
    c • twoWeylVector P b, (mem_dominantChamber P b _).mpr fun i hi ↦ ?_,
    add_sub_cancel_right _ _⟩
  · have hi' : |P.coroot' i x| ≤ c :=
      Finset.single_le_sum (f := fun i ↦ |P.coroot' i x|) (fun _ _ ↦ abs_nonneg _) hi
    rw [map_add, map_smul, coroot'_twoWeylVector P b hi, smul_eq_mul]
    linarith [neg_abs_le (P.coroot' i x)]
  · rw [map_smul, coroot'_twoWeylVector P b hi, smul_eq_mul]
    positivity

/-- The dominant weights span the entire weight module, not merely its root span, over every ring of
scalars `S`, such as `ℤ`. -/
@[simp]
theorem span_dominantChamber_eq_top {S : Type*} [Ring S] [Module S M] :
    Submodule.span S (dominantChamber P b) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := P.exists_mem_dominantChamber_sub_eq b x
  exact Submodule.sub_mem _ (Submodule.subset_span hμ) (Submodule.subset_span hν)

/-- A weight module finitely generated over a ring `S` has a finite set of dominant generators. For
`S = ℤ` these may be used as highest weights without losing any central or isogeny-lattice
directions. -/
theorem exists_finset_dominantChamber_span_eq_top (S : Type*) [Ring S] [Module S M]
    [Module.Finite S M] :
    ∃ s : Finset M, ↑s ⊆ dominantChamber P b ∧ Submodule.span S (s : Set M) = ⊤ := by
  have hfg : (Submodule.span S (dominantChamber P b)).FG := by
    rw [P.span_dominantChamber_eq_top b]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp hfg
  exact ⟨s, hs, hspan.symm.trans (P.span_dominantChamber_eq_top b)⟩

section Archimedean

variable [Archimedean R]

/-- Adding a sufficiently large nonnegative multiple of the sum of positive roots makes
a weight dominant, over an Archimedean ordered ring such as `ℤ` or `ℝ`. The shift stays in the
given weight module. -/
theorem exists_add_nsmul_twoWeylVector_mem_dominantChamber (x : M) :
    ∃ n : ℕ, x + n • twoWeylVector P b ∈ dominantChamber P b := by
  choose n hn using fun i ↦ Archimedean.arch (-P.coroot' i x) (two_pos : (0 : R) < 2)
  refine ⟨∑ i ∈ b.support, n i, (mem_dominantChamber P b _).mpr fun i hi ↦ ?_⟩
  have hle : n i • (2 : R) ≤ (∑ j ∈ b.support, n j) • (2 : R) :=
    nsmul_le_nsmul_left two_pos.le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
  rw [map_add, map_nsmul, coroot'_twoWeylVector P b hi, ← neg_le_iff_add_nonneg']
  exact (hn i).trans hle

/-- **Every weight lies below a dominant one** in integral root dominance, over an Archimedean
ordered ring. -/
theorem exists_mem_dominantChamber_rootLE (x : M) :
    ∃ y ∈ dominantChamber P b, P.rootLE b x y := by
  obtain ⟨n, hn⟩ := P.exists_add_nsmul_twoWeylVector_mem_dominantChamber b x
  refine ⟨_, hn, ?_⟩
  rw [rootLE_iff_sub_mem_posRootCone, add_sub_cancel_left, twoWeylVector_def]
  exact nsmul_mem (sum_root_mem_posRootCone_of_subset P b subset_rfl) n

/-- **Two weights have a common dominant upper bound exactly when they differ by an element of the
root lattice.** The two weights need not be dominant. -/
theorem exists_mem_dominantChamber_rootLE_and_rootLE_iff {x y : M} :
    (∃ z ∈ dominantChamber P b, P.rootLE b x z ∧ P.rootLE b y z) ↔ x - y ∈ P.rootSpan ℤ := by
  rw [← P.exists_rootLE_and_rootLE_iff b]
  constructor
  · rintro ⟨z, -, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hx, hy⟩
    obtain ⟨w, hw, hzw⟩ := P.exists_mem_dominantChamber_rootLE b z
    exact ⟨w, hw, P.rootLE_trans b hx hzw, P.rootLE_trans b hy hzw⟩

/-- Every class of weights modulo the root lattice contains a dominant weight. -/
theorem exists_mem_dominantChamber_mk_eq (q : M ⧸ P.rootSpan ℤ) :
    ∃ x ∈ dominantChamber P b, Submodule.Quotient.mk x = q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, hy, hxy⟩ := P.exists_mem_dominantChamber_rootLE b x
  exact ⟨y, hy, (Submodule.Quotient.eq _).mpr (P.sub_mem_rootSpan_of_rootLE b hxy)⟩

/-- **The dominant weights in one class modulo the root lattice are directed for integral root
dominance**: any two of them lie below a third one in the same class. With `Directed.finset_le`, so
does each finite family. -/
theorem directedOn_rootLE_setOf_mem_dominantChamber_mk_eq (q : M ⧸ P.rootSpan ℤ) :
    DirectedOn (P.rootLE b) {x ∈ dominantChamber P b | Submodule.Quotient.mk x = q} := by
  rintro x ⟨-, rfl⟩ y ⟨-, hy⟩
  obtain ⟨z, hz, hxz, hyz⟩ := (P.exists_mem_dominantChamber_rootLE_and_rootLE_iff b).mpr
    ((Submodule.Quotient.eq _).mp hy.symm)
  exact ⟨z, ⟨hz, (Submodule.Quotient.eq _).mpr (P.sub_mem_rootSpan_of_rootLE b hxz)⟩, hxz, hyz⟩

end Archimedean

end RootPairing
