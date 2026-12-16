/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.Triangularization

/-!
# Eigenvalue moduli

For an endomorphism `T` of a finite-dimensional complex vector space, `T.eigenvalueModuli` lists
the moduli `|λ|` of the eigenvalues of `T`, that is of the roots of its characteristic
polynomial, with multiplicity, in decreasing order and padded with zeros, as a function
`ℕ → ℝ`. It is the counterpart for eigenvalues of `LinearMap.singularValues`, against which it
is compared by Weyl's majorant theorem.

The ordering is by modulus: for `diag(1, -2)` the eigenvalue moduli are `2, 1`.

## Main definitions

* `LinearMap.eigenvalueModuli T`: the decreasingly sorted, zero-padded eigenvalue moduli of `T`.

## Main results

* `LinearMap.eigenvalueModuli_nonneg`, `LinearMap.eigenvalueModuli_antitone`: the eigenvalue
  moduli are nonnegative and nonincreasing.
* `LinearMap.eigenvalueModuli_of_finrank_le`: they vanish from the dimension on.
* `LinearMap.exists_mem_roots_charpoly_eigenvalueModuli_eq`: below the dimension, each is the
  modulus of an eigenvalue.
* `LinearMap.exists_le_roots_charpoly_map_norm_eq`: for `k` at most the dimension, the first `k`
  are, with multiplicity, the moduli of a submultiset of the eigenvalues.
* `LinearMap.map_norm_roots_charpoly`: those below the dimension are, with multiplicity, the
  moduli of all the eigenvalues.
* `LinearMap.prod_eigenvalueModuli_eq_norm_det`: the product of these is the norm of the
  determinant.
* `LinearMap.exists_prod_eigenvalueModuli_eq_norm_det_restrict`: for `k` at most the dimension,
  the product of the first `k` is the norm of the determinant of the restriction of `T` to an
  invariant subspace of dimension `k` (by Schur triangularization).
* `LinearMap.exists_invariant_norm_roots_charpoly_restrict_le`: some invariant subspace of
  codimension `i` carries only eigenvalues of modulus at most the `i`-th eigenvalue modulus.
* `LinearMap.eigenvalueModuli_eq_zero_of_isNilpotent`: a nilpotent endomorphism has all
  eigenvalue moduli `0`.

## References

* R. Bhatia, *Matrix Analysis*, Springer, 1997, notation before Theorem II.3.6, p. 42.
* R. A. Horn, C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 3.3.2, p. 171.
-/

public section

open Module Polynomial

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The moduli of the eigenvalues of `T`, with multiplicity, in decreasing order and
zero-padded: the analogue for complex eigenvalues of `LinearMap.singularValues`. -/
noncomputable def eigenvalueModuli (T : E →ₗ[ℂ] E) (i : ℕ) : ℝ :=
  ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).getD i 0

variable (T : E →ₗ[ℂ] E)

/-- The defining formula of the eigenvalue moduli. -/
theorem eigenvalueModuli_def (i : ℕ) :
    T.eigenvalueModuli i = ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).getD i 0 := (rfl)

/-- The sorted list of eigenvalue moduli has one entry for each dimension. -/
theorem length_sort_map_norm_roots_charpoly :
    ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).length = finrank ℂ E := by
  rw [Multiset.length_sort, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree,
    charpoly_natDegree]

/-- The eigenvalue moduli vanish from the dimension on. -/
@[simp]
theorem eigenvalueModuli_of_finrank_le {i : ℕ} (hi : finrank ℂ E ≤ i) :
    T.eigenvalueModuli i = 0 := by
  rw [eigenvalueModuli_def,
    List.getD_eq_default _ _ ((length_sort_map_norm_roots_charpoly T).trans_le hi)]

/-- Below the dimension, the eigenvalue moduli are the entries of the sorted list of moduli of
the roots of the characteristic polynomial. -/
private theorem eigenvalueModuli_eq_getElem {i : ℕ}
    (hi : i < ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)).length) :
    T.eigenvalueModuli i = ((T.charpoly.roots.map (‖·‖)).sort (· ≥ ·))[i] := by
  rw [eigenvalueModuli_def, List.getD_eq_getElem _ _ hi]

/-- Below the dimension, each eigenvalue modulus is the modulus of a root of the characteristic
polynomial, that is of an eigenvalue (`Module.End.hasEigenvalue_iff_isRoot_charpoly`). -/
theorem exists_mem_roots_charpoly_eigenvalueModuli_eq {i : ℕ} (hi : i < finrank ℂ E) :
    ∃ μ ∈ T.charpoly.roots, T.eigenvalueModuli i = ‖μ‖ := by
  rw [← length_sort_map_norm_roots_charpoly T] at hi
  have hmem := List.getElem_mem hi
  rw [Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ, hμi⟩ := hmem
  exact ⟨μ, hμ, by rw [T.eigenvalueModuli_eq_getElem hi, hμi]⟩

/-- For `k` at most the dimension, the first `k` eigenvalue moduli are, with multiplicity, the
moduli of a submultiset of the roots of the characteristic polynomial. -/
theorem exists_le_roots_charpoly_map_norm_eq {k : ℕ} (hk : k ≤ finrank ℂ E) :
    ∃ s ≤ T.charpoly.roots, s.map (‖·‖) = (Multiset.range k).map T.eigenvalueModuli := by
  set L := (T.charpoly.roots.map (‖·‖)).sort (· ≥ ·)
  have hlen : L.length = finrank ℂ E := length_sort_map_norm_roots_charpoly T
  -- the first `k` eigenvalue moduli are the first `k` entries of `L`
  have htake : (List.range k).map T.eigenvalueModuli = L.take k := by
    refine List.ext_getElem (by simp [hlen, hk]) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_take,
      T.eigenvalueModuli_eq_getElem (by
        rw [length_sort_map_norm_roots_charpoly]; simp at h₁; omega)]
  -- a prefix of `L` is a submultiset of the moduli of the roots, hence their image
  obtain ⟨l, hl⟩ := Quot.exists_rep T.charpoly.roots
  rw [Multiset.quot_mk_to_coe'] at hl
  have hsub : (L.take k : Multiset ℝ) ≤ ((l.map (‖·‖) : List ℝ) : Multiset ℝ) := by
    rw [← Multiset.map_coe, hl]
    calc (L.take k : Multiset ℝ) ≤ L := Multiset.coe_le.2 (List.take_sublist k L).subperm
      _ = _ := Multiset.sort_eq _ _
  obtain ⟨l', hperm, hl'⟩ := Multiset.coe_le.1 hsub
  obtain ⟨l'', hl'', rfl⟩ := List.sublist_map_iff.1 hl'
  refine ⟨l'', ?_, ?_⟩
  · rw [← hl]
    exact Multiset.coe_le.2 hl''.subperm
  · rw [Multiset.map_coe, Multiset.range, Multiset.map_coe, htake]
    exact Multiset.coe_eq_coe.2 hperm

/-- The eigenvalue moduli below the dimension are, with multiplicity, the moduli of the roots of
the characteristic polynomial. -/
theorem map_norm_roots_charpoly :
    T.charpoly.roots.map (‖·‖) = (Multiset.range (finrank ℂ E)).map T.eigenvalueModuli := by
  obtain ⟨s, hs, hsm⟩ := T.exists_le_roots_charpoly_map_norm_eq le_rfl
  have hcard : Multiset.card T.charpoly.roots ≤ Multiset.card s := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree]
    simpa using (congrArg Multiset.card hsm).ge
  rw [← Multiset.eq_of_le_of_card_le hs hcard, hsm]

/-- If the moduli of the elements of a multiset `s` of complex numbers are, with multiplicity,
the first `k` eigenvalue moduli of `T`, then the norm of the product of `s` is the product of
those eigenvalue moduli. -/
theorem norm_prod_eq_prod_eigenvalueModuli {s : Multiset ℂ} {k : ℕ}
    (hsm : s.map (‖·‖) = (Multiset.range k).map T.eigenvalueModuli) :
    ‖s.prod‖ = ∏ i ∈ Finset.range k, T.eigenvalueModuli i := by
  rw [Multiset.norm_prod, hsm, Finset.prod_eq_multiset_prod, Finset.range_val]

/-- The product of all eigenvalue moduli is the norm of the determinant. -/
theorem prod_eigenvalueModuli_eq_norm_det :
    ∏ i ∈ Finset.range (finrank ℂ E), T.eigenvalueModuli i = ‖T.det‖ := by
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    T.norm_prod_eq_prod_eigenvalueModuli T.map_norm_roots_charpoly]

/-- For `k` at most the dimension, the product of the `k` largest eigenvalue moduli of `T` is the
norm of the determinant of the restriction of `T` to some invariant subspace of dimension `k`. -/
theorem exists_prod_eigenvalueModuli_eq_norm_det_restrict {k : ℕ} (hk : k ≤ finrank ℂ E) :
    ∃ (V : Submodule ℂ E) (hV : ∀ x ∈ V, T x ∈ V), finrank ℂ V = k ∧
      ∏ i ∈ Finset.range k, T.eigenvalueModuli i = ‖(T.restrict hV).det‖ := by
  obtain ⟨s, hs, hsm⟩ := T.exists_le_roots_charpoly_map_norm_eq hk
  obtain ⟨V, hV, hfin, hroots⟩ := T.exists_invariant_finrank_eq_roots_charpoly_restrict hs
  have hcard : Multiset.card s = k := by
    simpa using congrArg Multiset.card hsm
  refine ⟨V, hV, hfin.trans hcard, ?_⟩
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), hroots,
    T.norm_prod_eq_prod_eigenvalueModuli hsm]

/-- The eigenvalue moduli are nonnegative. -/
theorem eigenvalueModuli_nonneg (i : ℕ) : 0 ≤ T.eigenvalueModuli i := by
  rcases lt_or_ge i (finrank ℂ E) with hi | hi
  · obtain ⟨μ, -, hμ⟩ := T.exists_mem_roots_charpoly_eigenvalueModuli_eq hi
    exact hμ ▸ norm_nonneg μ
  · exact (T.eigenvalueModuli_of_finrank_le hi).ge

grind_pattern eigenvalueModuli_nonneg => T.eigenvalueModuli i

/-- The eigenvalue moduli are nonincreasing. -/
theorem eigenvalueModuli_antitone : Antitone T.eigenvalueModuli := by
  intro i j hij
  rcases lt_or_ge j (finrank ℂ E) with hj | hj
  · rw [← length_sort_map_norm_roots_charpoly T] at hj
    rw [T.eigenvalueModuli_eq_getElem hj, T.eigenvalueModuli_eq_getElem (hij.trans_lt hj)]
    exact (Multiset.pairwise_sort _ _).sortedGE.getElem_ge_getElem_of_le hij
  · exact (T.eigenvalueModuli_of_finrank_le hj).trans_le (T.eigenvalueModuli_nonneg i)

/-- For `i` at most the dimension, `T` has an invariant subspace of codimension `i` on which all
its eigenvalues have modulus at most the `i`-th eigenvalue modulus of `T`. -/
theorem exists_invariant_norm_roots_charpoly_restrict_le {i : ℕ} (hi : i ≤ finrank ℂ E) :
    ∃ (W : Submodule ℂ E) (hW : ∀ x ∈ W, T x ∈ W), finrank ℂ W + i = finrank ℂ E ∧
      ∀ μ ∈ (T.restrict hW).charpoly.roots, ‖μ‖ ≤ T.eigenvalueModuli i := by
  -- `W` carries the roots left after removing `i` roots of largest modulus.
  obtain ⟨s, hs, hsm⟩ := T.exists_le_roots_charpoly_map_norm_eq hi
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 hs
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
  have htm : t.map (‖·‖) = (Multiset.range j).map fun l ↦ T.eigenvalueModuli (i + l) := by
    have h := T.map_norm_roots_charpoly
    rw [ht, Multiset.map_add, hsm, hj, Multiset.range_add, Multiset.map_add,
      Multiset.map_map] at h
    exact add_left_cancel h
  obtain ⟨W, hW, hfin, hroots⟩ :=
    T.exists_invariant_finrank_eq_roots_charpoly_restrict (ht ▸ Multiset.le_add_left t s)
  refine ⟨W, hW, ?_, fun μ hμ ↦ ?_⟩
  · have hcard : Multiset.card t = j := by simpa using congrArg Multiset.card htm
    omega
  · have hmem := Multiset.mem_map_of_mem (‖·‖) (hroots ▸ hμ)
    rw [htm, Multiset.mem_map] at hmem
    obtain ⟨l, -, hl⟩ := hmem
    exact hl ▸ T.eigenvalueModuli_antitone (Nat.le_add_right i l)

/-- A nilpotent endomorphism has all eigenvalue moduli `0`, although its singular values need
not vanish. -/
@[simp]
theorem eigenvalueModuli_eq_zero_of_isNilpotent {T : E →ₗ[ℂ] E} (hT : IsNilpotent T) (i : ℕ) :
    T.eigenvalueModuli i = 0 := by
  rcases lt_or_ge i (finrank ℂ E) with hi | hi
  · obtain ⟨μ, hμ, hμi⟩ := T.exists_mem_roots_charpoly_eigenvalueModuli_eq hi
    rw [hT.charpoly_eq_X_pow_finrank, roots_X_pow, Multiset.mem_nsmul] at hμ
    rw [hμi, Multiset.mem_singleton.1 hμ.2, norm_zero]
  · exact T.eigenvalueModuli_of_finrank_le hi

end LinearMap
