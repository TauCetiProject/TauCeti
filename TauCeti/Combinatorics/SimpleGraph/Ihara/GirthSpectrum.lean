/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.Girth
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Forest and spectral criteria from Ihara zeta

The formal Ihara zeta function determines all positive-length closed non-backtracking counts.
For a finite graph these counts also determine the girth. Vanishing of the positive counts is
equivalent to acyclicity, so the zeta function and reversed Hashimoto characteristic polynomial
of a forest are one. Newton's identity also bounds the nilpotence index of its Hashimoto matrix.
-/

public section

open Matrix PowerSeries

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem coeff_logOf_iharaZeta_mul (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) :
    coeff m (logOf G.iharaZeta) * (m : ℚ) = G.closedNonBacktrackingCount m := by
  rw [logOf_iharaZeta, coeff_mk, div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]

/-- Two formal Ihara zeta functions agree exactly when their positive-length counts agree. -/
theorem iharaZeta_eq_iff_closedNonBacktrackingCount_eq :
    G.iharaZeta = H.iharaZeta ↔
      ∀ m : ℕ, 0 < m → G.closedNonBacktrackingCount m = H.closedNonBacktrackingCount m := by
  constructor
  · intro h m hm
    apply Nat.cast_injective (R := ℚ)
    rw [← coeff_logOf_iharaZeta_mul G hm, ← coeff_logOf_iharaZeta_mul H hm, h]
  · intro h
    rw [iharaZeta_def, iharaZeta_def]
    congr 1
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [h m (Nat.pos_of_ne_zero hm)]

private theorem iharaZeta_eq_one_iff_count_eq_zero :
    G.iharaZeta = 1 ↔ ∀ m : ℕ, 0 < m → G.closedNonBacktrackingCount m = 0 := by
  constructor
  · intro h m hm
    apply Nat.cast_injective (R := ℚ)
    rw [← coeff_logOf_iharaZeta_mul G hm, h, logOf_one, map_zero, zero_mul, Nat.cast_zero]
  · intro h
    have hexp : (PowerSeries.mk fun m ↦ (G.closedNonBacktrackingCount m : ℚ) / m) = 0 := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · simp [h m (Nat.pos_of_ne_zero hm)]
    simp [iharaZeta_def, hexp, subst_zero_eq_C_constantCoeff]

/-- The Ihara zeta function of a forest is one. -/
theorem IsAcyclic.iharaZeta_eq_one (hG : G.IsAcyclic) : G.iharaZeta = 1 :=
  iharaZeta_eq_one_iff_count_eq_zero.mpr fun _ hm ↦ hG.closedNonBacktrackingCount_eq_zero hm

section CountIff

variable [Finite G.Dart] [Finite H.Dart]

/-- The Ihara zeta function is one precisely for a forest. -/
theorem iharaZeta_eq_one_iff_isAcyclic : G.iharaZeta = 1 ↔ G.IsAcyclic :=
  iharaZeta_eq_one_iff_count_eq_zero.trans G.isAcyclic_iff_closedNonBacktrackingCount_eq_zero.symm

/-- The positive-length non-backtracking counts determine the extended girth. -/
theorem egirth_eq_of_closedNonBacktrackingCount_eq
    (h : ∀ m : ℕ, 0 < m → G.closedNonBacktrackingCount m = H.closedNonBacktrackingCount m) :
    G.egirth = H.egirth := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  change G.egirth ≤ (m : ℕ∞) ↔ H.egirth ≤ (m : ℕ∞)
  rw [G.egirth_le_iff_exists_closedNonBacktrackingCount_pos,
    H.egirth_le_iff_exists_closedNonBacktrackingCount_pos]
  exact ⟨fun ⟨k, hk, hkm, hp⟩ ↦ ⟨k, hk, hkm, h k hk ▸ hp⟩,
    fun ⟨k, hk, hkm, hp⟩ ↦ ⟨k, hk, hkm, (h k hk).symm ▸ hp⟩⟩

/-- The Ihara zeta function determines the extended girth. -/
theorem egirth_eq_of_iharaZeta_eq (h : G.iharaZeta = H.iharaZeta) :
    G.egirth = H.egirth :=
  egirth_eq_of_closedNonBacktrackingCount_eq (iharaZeta_eq_iff_closedNonBacktrackingCount_eq.mp h)

end CountIff

section Hashimoto

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The reversed Hashimoto characteristic polynomial over `ℚ` is one precisely for a forest. -/
theorem charpolyRev_hashimotoMatrix_eq_one_iff_isAcyclic :
    (G.hashimotoMatrix ℚ).charpolyRev = 1 ↔ G.IsAcyclic := by
  rw [← iharaZeta_eq_one_iff_isAcyclic]
  constructor
  · intro h
    simpa [h] using G.iharaZeta_mul_charpolyRev
  · intro h
    apply Polynomial.coe_injective
    simpa [h] using G.iharaZeta_mul_charpolyRev

private theorem hashimotoMatrix_pow_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (m : ℕ) :
    (G.hashimotoMatrix R ^ m).map f = G.hashimotoMatrix S ^ m := by
  rw [Matrix.map_pow, hashimotoMatrix_map f (map_zero f) (map_one f)]

/-- For a forest the dart-cardinality power of its Hashimoto matrix is zero over every semiring. -/
theorem IsAcyclic.hashimotoMatrix_pow_card_eq_zero {R : Type*} [Semiring R]
    (hG : G.IsAcyclic) :
    G.hashimotoMatrix R ^ Fintype.card G.Dart = 0 := by
  have hz : G.hashimotoMatrix ℤ ^ Fintype.card G.Dart = 0 :=
    Matrix.pow_card_eq_zero_of_trace_pow_eq_zero fun j hj _ ↦ by
      rw [trace_hashimotoMatrix_pow hj.ne', hG.closedNonBacktrackingCount_eq_zero hj, Nat.cast_zero]
  have hN : G.hashimotoMatrix ℕ ^ Fintype.card G.Dart = 0 := by
    apply Matrix.map_injective (f := Nat.castRingHom ℤ) (Nat.cast_injective (R := ℤ))
    simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using hz
  simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using
    congrArg (fun M : Matrix G.Dart G.Dart ℕ ↦ M.map (Nat.castRingHom R)) hN

/-- Over a characteristic-zero semiring, Hashimoto nilpotence characterizes forests. -/
theorem isNilpotent_hashimotoMatrix_iff_isAcyclic {R : Type*} [Semiring R] [CharZero R] :
    IsNilpotent (G.hashimotoMatrix R) ↔ G.IsAcyclic := by
  refine ⟨?_, fun hG ↦ ⟨Fintype.card G.Dart,
    hG.hashimotoMatrix_pow_card_eq_zero⟩⟩
  rintro ⟨m, hm⟩
  have hN : G.hashimotoMatrix ℕ ^ m = 0 := by
    apply Matrix.map_injective (f := Nat.castRingHom R) (Nat.cast_injective (R := R))
    simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using hm
  have hZ : IsNilpotent (G.hashimotoMatrix ℤ) := by
    refine ⟨m, ?_⟩
    simpa only [hashimotoMatrix_pow_map, Matrix.map_zero _ (map_zero _)] using
      congrArg (fun M : Matrix G.Dart G.Dart ℕ ↦ M.map (Nat.castRingHom ℤ)) hN
  refine G.isAcyclic_iff_closedNonBacktrackingCount_eq_zero.mpr fun k hk ↦ ?_
  apply Nat.cast_injective (R := ℤ)
  rw [← trace_hashimotoMatrix_pow hk.ne', Nat.cast_zero]
  have htrace := Matrix.isNilpotent_trace_of_isNilpotent (hZ.pow_of_pos hk.ne')
  exact htrace.eq_zero

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]

/-- Reversed Hashimoto characteristic polynomials determine all positive-length counts. -/
theorem closedNonBacktrackingCount_eq_of_charpolyRev_hashimotoMatrix_eq
    {R : Type*} [CommRing R] [CharZero R]
    (h : (G.hashimotoMatrix R).charpolyRev = (H.hashimotoMatrix R).charpolyRev)
    {m : ℕ} (hm : 0 < m) :
    G.closedNonBacktrackingCount m = H.closedNonBacktrackingCount m := by
  apply Nat.cast_injective (R := R)
  rw [← trace_hashimotoMatrix_pow hm.ne', ← trace_hashimotoMatrix_pow hm.ne']
  exact Matrix.trace_pow_eq_of_charpolyRev_eq h hm

/-- Reversed Hashimoto characteristic polynomials determine the extended girth. -/
theorem egirth_eq_of_charpolyRev_hashimotoMatrix_eq
    {R : Type*} [CommRing R] [CharZero R]
    (h : (G.hashimotoMatrix R).charpolyRev = (H.hashimotoMatrix R).charpolyRev) :
    G.egirth = H.egirth :=
  egirth_eq_of_closedNonBacktrackingCount_eq
    (fun _ hm ↦ closedNonBacktrackingCount_eq_of_charpolyRev_hashimotoMatrix_eq h hm)

private theorem trace_adjMatrix_pow_two_eq_twice_card_edges {S : Type*} [Semiring S]
    (G' : SimpleGraph V) [DecidableRel G'.Adj] :
    (G'.adjMatrix S ^ 2).trace = 2 * (G'.edgeFinset.card : S) := by
  rw [pow_two, Matrix.trace]
  simp only [Matrix.diag_apply, G'.adjMatrix_mul_self_apply_self, ← Nat.cast_sum,
    G'.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

omit [DecidableEq V] in
private theorem isAcyclic_of_isRegularOfDegree_le_one {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hd : d ≤ 1) : G.IsAcyclic := by
  classical
  have hb : G.hashimotoMatrix ℕ = 0 := by
    ext a b
    have hs : ∑ c, G.hashimotoMatrix ℕ a c = 0 := by
      rw [sum_row_hashimotoMatrix, hG.degree_eq, Nat.sub_eq_zero_of_le hd, Nat.cast_id]
    have h := Finset.single_le_sum (f := G.hashimotoMatrix ℕ a)
      (fun c _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    rw [hs] at h
    exact Nat.eq_zero_of_le_zero h
  exact isNilpotent_hashimotoMatrix_iff_isAcyclic.mp (hb ▸ IsNilpotent.zero)

open Finset in
private theorem prod_adjEigenvalues_eq_of_adjMatrix_charpoly_eq {M : Type*} [CommMonoid M]
    (h : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly) (f : ℝ → M) :
    (∏ v, f ((G.isHermitian_adjMatrix ℝ).eigenvalues v)) =
      ∏ v, f ((H.isHermitian_adjMatrix ℝ).eigenvalues v) := by
  have hroot := congrArg Polynomial.roots h
  rw [(G.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues,
    (H.isHermitian_adjMatrix ℝ).roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id] at hroot
  have hprod := congrArg (fun s : Multiset ℝ ↦ (s.map f).prod) hroot
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.id_comp,
    Function.comp_def, id_eq] using hprod

private theorem isGreatest_spectrum_adjMatrix_largestEigenvalue (G' : SimpleGraph V)
    [DecidableRel G'.Adj] [Nonempty V] :
    IsGreatest (spectrum ℝ (G'.adjMatrix ℝ)) G'.largestEigenvalue := by
  refine ⟨?_, ?_⟩
  · rw [G'.largestEigenvalue_def]
    exact G'.adjEigenvalues_mem_spectrum _
  intro x hx
  obtain ⟨i, rfl⟩ := (G'.isHermitian_adjMatrix ℝ).spectrum_real_eq_range_eigenvalues ▸ hx
  simpa [Matrix.IsHermitian.eigenvalues, G'.adjEigenvalues_def] using
    G'.adjEigenvalues_le_largestEigenvalue
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)

/-- The adjacency characteristic polynomial of a finite regular graph determines its extended
girth. A cospectral graph has the same number of vertices and, when nonempty, is regular of the
same degree. The case of regular degree zero or one gives forests on both sides. -/
theorem egirth_eq_of_isRegularOfDegree_of_adjMatrix_charpoly_eq {d : ℕ}
    (hG : G.IsRegularOfDegree d)
    (h : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly) : G.egirth = H.egirth := by
  have hn : Fintype.card V = Fintype.card W := by
    simpa only [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree h
  cases isEmpty_or_nonempty V with
  | inl heV =>
    have heW : IsEmpty W := Fintype.card_eq_zero_iff.mp (by simpa using hn.symm)
    have hAG : G.IsAcyclic := fun v ↦ isEmptyElim v
    have hAH : H.IsAcyclic := fun v ↦ isEmptyElim v
    rw [hAG.egirth_eq_top, hAH.egirth_eq_top]
  | inr hV =>
    have hW : Nonempty W := Fintype.card_pos_iff.mp (hn ▸ Fintype.card_pos)
    have htr := Matrix.trace_pow_eq_of_charpoly_eq h 2
    rw [trace_adjMatrix_pow_two_eq_twice_card_edges,
      trace_adjMatrix_pow_two_eq_twice_card_edges] at htr
    have he : G.edgeFinset.card = H.edgeFinset.card := by
      exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) htr)
    have hspec : spectrum ℝ (G.adjMatrix ℝ) = spectrum ℝ (H.adjMatrix ℝ) := by
      ext x
      simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, h]
    have hLargest : G.largestEigenvalue = H.largestEigenvalue :=
      (isGreatest_spectrum_adjMatrix_largestEigenvalue G).unique
        (hspec.symm ▸ isGreatest_spectrum_adjMatrix_largestEigenvalue H)
    have hbound : (Fintype.card W : ℝ) * H.largestEigenvalue = 2 * H.edgeFinset.card := by
      rw [← hLargest, ← hn, ← he]
      exact G.card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff.mpr ⟨d, hG⟩
    obtain ⟨e, hH⟩ := H.card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff.mp hbound
    have hd : e = d := Nat.cast_injective (R := ℝ)
      (hH.largestEigenvalue_eq.symm.trans (hLargest.symm.trans hG.largestEigenvalue_eq))
    subst e
    by_cases hsmall : d ≤ 1
    · rw [(isAcyclic_of_isRegularOfDegree_le_one hG hsmall).egirth_eq_top,
        (isAcyclic_of_isRegularOfDegree_le_one hH hsmall).egirth_eq_top]
    · obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
      have hq : 1 ≤ q := by omega
      apply egirth_eq_of_charpolyRev_hashimotoMatrix_eq (R := ℝ)
      rw [charpolyRev_hashimotoMatrix_of_isRegularOfDegree hG hq,
        charpolyRev_hashimotoMatrix_of_isRegularOfDegree hH hq, hn, he]
      congr 1
      exact prod_adjEigenvalues_eq_of_adjMatrix_charpoly_eq h fun x ↦
        1 - Polynomial.C x * Polynomial.X + Polynomial.C (q : ℝ) * Polynomial.X ^ 2

end Hashimoto
end SimpleGraph
