/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Data.Finset.Max

/-!
# Broken circuits of a matroid

Fix a linear order on the elements of a matroid `M`. A *broken circuit* is a set `C \ {u}`,
where `C` is a circuit of `M` and `u` its largest element (`Matroid.IsBrokenCircuit`). A set
*contains no broken circuit* (`Matroid.NoBrokenCircuit`) if no broken circuit is a subset of it.
The sets without a broken circuit form a simplicial complex, the broken circuit complex, whose
face numbers are the coefficients of the characteristic polynomial (Whitney's broken circuit
theorem).

In a finitary matroid every circuit is finite, so it has a broken circuit, and hence a set
without a broken circuit inside the ground set is independent (`Matroid.NoBrokenCircuit.indep`).
The main result here is a description by closures
(`Matroid.noBrokenCircuit_iff_forall_notMem_closure`): `S` contains no broken circuit exactly
when no element `u` of the ground set lies in the closure of the elements of `S` below `u`.

This description makes the behaviour under single-element minors transparent. Let `e` be the
smallest element of the ground set and suppose it is not a loop. Then a set `S` contains no broken
circuit of `M ＼ {e}` exactly when `S \ {e}` contains no broken circuit of `M`
(`Matroid.noBrokenCircuit_delete_iff`), and a set `T` contains no broken circuit of `M ／ {e}`
exactly when `insert e T` contains no broken circuit of `M`
(`Matroid.noBrokenCircuit_contract_iff`). Both minors carry the order of `M`. This splitting of
the broken circuit complex at its smallest element is the combinatorial step in the proof of
Whitney's theorem by deletion and contraction.

## References

* H. Whitney, *A logical expansion in mathematics*, Bull. Amer. Math. Soc. 38 (1932), 572–579.
* R. P. Stanley, *An introduction to hyperplane arrangements*, Definition 4.10.
-/

public section

open Set

namespace Matroid

variable {α : Type*} [LinearOrder α] {M : Matroid α} {B C S T : Set α} {e u : α}

/-- A *broken circuit* of a matroid on a linearly ordered type is a set `C \ {u}`, where `C` is a
circuit and `u` is its largest element. -/
def IsBrokenCircuit (M : Matroid α) (B : Set α) : Prop :=
  ∃ C u, M.IsCircuit C ∧ IsGreatest C u ∧ B = C \ {u}

/-- A set *contains no broken circuit* of `M` if no broken circuit of `M` is a subset of it. -/
def NoBrokenCircuit (M : Matroid α) (S : Set α) : Prop :=
  ∀ ⦃B⦄, M.IsBrokenCircuit B → ¬ B ⊆ S

/-- Unfolding `Matroid.IsBrokenCircuit`. -/
lemma isBrokenCircuit_iff :
    M.IsBrokenCircuit B ↔ ∃ C u, M.IsCircuit C ∧ IsGreatest C u ∧ B = C \ {u} :=
  Iff.rfl

/-- Unfolding `Matroid.NoBrokenCircuit`. -/
lemma noBrokenCircuit_iff : M.NoBrokenCircuit S ↔ ∀ ⦃B⦄, M.IsBrokenCircuit B → ¬ B ⊆ S :=
  Iff.rfl

/-- Removing the largest element of a circuit gives a broken circuit. -/
lemma IsCircuit.isBrokenCircuit_sdiff (hC : M.IsCircuit C) (hu : IsGreatest C u) :
    M.IsBrokenCircuit (C \ {u}) :=
  ⟨C, u, hC, hu, rfl⟩

/-- A broken circuit lies in the ground set. -/
lemma IsBrokenCircuit.subset_ground (hB : M.IsBrokenCircuit B) : B ⊆ M.E := by
  obtain ⟨C, u, hC, -, rfl⟩ := hB
  exact sdiff_subset.trans hC.subset_ground

/-- A circuit of a finitary matroid contains a broken circuit: it is finite and nonempty, so it
has a largest element. -/
lemma IsCircuit.exists_isBrokenCircuit_subset [M.Finitary] (hC : M.IsCircuit C) :
    ∃ B, M.IsBrokenCircuit B ∧ B ⊆ C := by
  have hmax := hC.finite.toFinset.isGreatest_max' (hC.finite.toFinset_nonempty.2 hC.nonempty)
  rw [Finite.coe_toFinset] at hmax
  exact ⟨_, hC.isBrokenCircuit_sdiff hmax, sdiff_subset⟩

/-- The empty set is a broken circuit exactly when the matroid has a loop. -/
lemma isBrokenCircuit_empty_iff : M.IsBrokenCircuit ∅ ↔ ∃ e, M.IsLoop e := by
  refine ⟨fun ⟨C, u, hC, hu, hCu⟩ ↦ ⟨u, ?_⟩, fun ⟨e, he⟩ ↦ ?_⟩
  · rwa [← singleton_isCircuit, ← subset_singleton_iff_eq.1 (sdiff_eq_empty.1 hCu.symm)
      |>.resolve_left (nonempty_of_mem hu.1).ne_empty]
  · simpa using (singleton_isCircuit.2 he).isBrokenCircuit_sdiff isGreatest_singleton

/-- If `M` has a loop, then every set contains the broken circuit `∅`. -/
lemma IsLoop.not_noBrokenCircuit (he : M.IsLoop e) : ¬ M.NoBrokenCircuit S :=
  fun h ↦ h (isBrokenCircuit_empty_iff.2 ⟨e, he⟩) (empty_subset S)

/-- A subset of a set without a broken circuit has no broken circuit. -/
lemma NoBrokenCircuit.subset (hS : M.NoBrokenCircuit S) (hTS : T ⊆ S) : M.NoBrokenCircuit T :=
  fun _ hB hBT ↦ hS hB (hBT.trans hTS)

/-- The empty set contains no broken circuit exactly when the matroid is loopless. -/
@[simp]
lemma noBrokenCircuit_empty_iff : M.NoBrokenCircuit ∅ ↔ M.Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  refine ⟨fun h e _ he ↦ h (isBrokenCircuit_empty_iff.2 ⟨e, he⟩) subset_rfl, fun h B hB hB0 ↦ ?_⟩
  obtain ⟨e, he⟩ := isBrokenCircuit_empty_iff.1 (subset_empty_iff.1 hB0 ▸ hB)
  exact h e he.mem_ground he

/-- In a finitary matroid, a set inside the ground set that contains no broken circuit is
independent. -/
lemma NoBrokenCircuit.indep [M.Finitary] (hS : M.NoBrokenCircuit S) (hSE : S ⊆ M.E) :
    M.Indep S := by
  by_contra hI
  obtain ⟨C, hCS, hC⟩ := (not_indep_iff hSE).1 hI |>.exists_isCircuit_subset
  obtain ⟨B, hB, hBC⟩ := hC.exists_isBrokenCircuit_subset
  exact hS hB (hBC.trans hCS)

/-- A set `S` contains no broken circuit exactly when no element `u` of the ground set lies in
the closure of the elements of `S` smaller than `u`. -/
theorem noBrokenCircuit_iff_forall_notMem_closure :
    M.NoBrokenCircuit S ↔ ∀ u ∈ M.E, u ∉ M.closure (S ∩ Iio u) := by
  refine ⟨fun h u hu hcl ↦ ?_, fun h B ⟨C, u, hC, hu, hB⟩ hBS ↦ ?_⟩
  · -- The fundamental circuit of `u` over a basis `I` of `S ∩ Iio u` has largest element `u`,
    -- and its broken circuit lies in `I`.
    obtain ⟨I, hI⟩ := M.exists_isBasis' (S ∩ Iio u)
    rw [← hI.closure_eq_closure] at hcl
    have huI : u ∉ I := fun h ↦ lt_irrefl u (hI.subset h).2
    have hsub := M.fundCircuit_subset_insert u I
    refine h ((hI.indep.fundCircuit_isCircuit hcl huI).isBrokenCircuit_sdiff
      ⟨M.mem_fundCircuit u I, fun x hx ↦ ?_⟩) fun x hx ↦ ?_
    · obtain rfl | hx := hsub hx
      exacts [le_rfl, (hI.subset hx).2.le]
    · exact (hI.subset ((hsub hx.1).resolve_left hx.2)).1
  · -- `u` is in the closure of `C \ {u}`, which consists of elements of `S` below `u`.
    subst hB
    have hsub : C \ {u} ⊆ S ∩ Iio u := fun x hx ↦ ⟨hBS hx, lt_of_le_of_ne (hu.2 hx.1) hx.2⟩
    exact h u (hC.subset_ground hu.1)
      (M.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem hu.1))

/-- If `e` is a lower bound of the ground set, then the elements of any set below `e` span only
the loops. -/
private lemma closure_inter_Iio_eq_loops (hmin : e ∈ lowerBounds M.E) (X : Set α) :
    M.closure (X ∩ Iio e) = M.loops := by
  rw [← closure_inter_ground, ← closure_empty]
  congr 1
  exact eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt hx.1.2 (hmin hx.2)

/-- Let `e` be the smallest element of the ground set, and not a loop. Then a set `S` contains no
broken circuit of the deletion `M ＼ {e}` exactly when `S \ {e}` contains no broken circuit
of `M`. -/
theorem noBrokenCircuit_delete_iff (hmin : e ∈ lowerBounds M.E)
    (he : M.IsNonloop e) : (M ＼ {e}).NoBrokenCircuit S ↔ M.NoBrokenCircuit (S \ {e}) := by
  simp only [noBrokenCircuit_iff_forall_notMem_closure, delete_ground, delete_closure_eq,
    sdiff_inter_right_comm]
  refine ⟨fun h u hu hcl ↦ ?_, fun h u hu hcl ↦ h u hu.1 hcl.1⟩
  obtain rfl | hue := eq_or_ne u e
  · rw [← sdiff_inter_right_comm, closure_inter_Iio_eq_loops hmin] at hcl
    exact he.not_isLoop hcl
  · exact h u ⟨hu, hue⟩ ⟨hcl, hue⟩

/-- Let `e` be the smallest element of the ground set, and not a loop. Then a set `T` contains no
broken circuit of the contraction `M ／ {e}` exactly when `insert e T` contains no broken circuit
of `M`. -/
theorem noBrokenCircuit_contract_iff (hmin : e ∈ lowerBounds M.E)
    (he : M.IsNonloop e) : (M ／ {e}).NoBrokenCircuit T ↔ M.NoBrokenCircuit (insert e T) := by
  simp only [noBrokenCircuit_iff_forall_notMem_closure, contract_ground, contract_closure_eq]
  -- Below an element `u ≠ e` of the ground set, `insert e T` consists of `e` and `T`.
  have hins : ∀ u ∈ M.E, u ≠ e → insert e T ∩ Iio u = T ∩ Iio u ∪ {e} := fun u hu hue ↦ by
    rw [insert_inter_of_mem (lt_of_le_of_ne (hmin hu) hue.symm), insert_eq, union_comm]
  refine ⟨fun h u hu hcl ↦ ?_, fun h u hu hcl ↦ h u hu.1 (hins u hu.1 hu.2 ▸ hcl.1)⟩
  obtain rfl | hue := eq_or_ne u e
  · rw [closure_inter_Iio_eq_loops hmin] at hcl
    exact he.not_isLoop hcl
  · exact h u ⟨hu, hue⟩ ⟨hins u hu hue ▸ hcl, hue⟩

end Matroid
