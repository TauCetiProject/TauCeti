/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Ideal

import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

/-!
# The factorial ideals of the full cyclotomic completion: reference values

The factorial ideal `H_{R,N}` at precision `N` is the kernel of the projection of the full
cyclotomic completion to `R[q]/(P_{N-1})`. At precision `1` it is the whole ring, so the quotient
is zero. At precision `2`, where `P_1 = 1 - q`, membership is the vanishing of the constant Taylor
coefficient at the root `1` of `Φ_1`. Over `ℤ`, for `N ≥ 1`, `P_{N-1}` lies in `H_{ℤ,N}` but not
in `H_{ℤ,N+1}`. At precision `3` the quotient equivalence keeps the residues of `q`, `q ^ 2` and
`1 - q`; the last keeps its sign, since over `ℤ` the residues of `1 - q` and `q - 1` modulo `P_2`
are distinct.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-- At precision `1` the factorial ideal is the whole ring, so the quotient is zero. -/
example (R : Type*) [CommRing R] :
    factorialIdeal R 1 = ⊤ ∧ Subsingleton (CycloCompletion R {n | 0 < n} ⧸ factorialIdeal R 1) :=
  ⟨factorialIdeal_one, Ideal.Quotient.subsingleton_iff.2 factorialIdeal_one⟩

/-- At precision `2`, membership is the vanishing of the constant Taylor coefficient at the root
`1` of `Φ_1`. -/
example (R : Type*) [CommRing R] (x : CycloCompletion R {n | 0 < n}) :
    x ∈ factorialIdeal R 2 ↔
      PowerSeries.constantCoeff (taylorAt (n := 1) Nat.one_pos (1 : R) (by simp) x) = 0 := by
  have hdvd : cyclotomic 1 R ∣ (factorialIndex R 1 : R[X]) :=
    (associated_factorialIndex 1).dvd_iff_dvd_right.2
      (by simpa using cyclotomic_pow_dvd_factorialPoly (R := R) (d := 1) (k := 1) (N := 1) le_rfl)
  rw [mem_factorialIdeal_iff_factorialDigit_eq_zero, constantCoeff_taylorAt,
    evalRoot_eq_aeval_of_proj_eq_mk _ _ _ hdvd (proj_factorialIndex x 1)]
  obtain ⟨c, hc⟩ : ∃ c, x.factorialDigit 0 = C c :=
    ⟨_, eq_C_of_degree_le_zero (degree_factorialDigit_le x 0)⟩
  simp [hc, factorialPoly_zero]

/-- Over `ℤ`, `P_{N-1}` lies in the factorial ideal at precision `N ≥ 1` but not at `N + 1`. -/
example (N : ℕ) (hN : 1 ≤ N) :
    fromPoly ℤ {n | 0 < n} (factorialPoly ℤ (N - 1)) ∈ factorialIdeal ℤ N ∧
      fromPoly ℤ {n | 0 < n} (factorialPoly ℤ (N - 1)) ∉ factorialIdeal ℤ (N + 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  exact ⟨fromPoly_factorialPoly_mem_factorialIdeal M,
    fromPoly_factorialPoly_notMem_factorialIdeal M⟩

/-- At precision `3`, the quotient equivalence keeps the residues of `q` and `q ^ 2`. -/
example :
    quotientFactorialIdealAlgEquiv ℤ 3 (Ideal.Quotient.mk _ (fromPoly ℤ {n | 0 < n} X)) =
        AdjoinRoot.mk _ X ∧
      quotientFactorialIdealAlgEquiv ℤ 3 (Ideal.Quotient.mk _ (fromPoly ℤ {n | 0 < n} (X ^ 2))) =
        AdjoinRoot.mk _ (X ^ 2) :=
  ⟨quotientFactorialIdealAlgEquiv_mk_fromPoly 3 X, quotientFactorialIdealAlgEquiv_mk_fromPoly 3 _⟩

/-- At precision `3`, the quotient equivalence keeps the residue of `1 - q` with its sign: over `ℤ`
it is not the residue of `q - 1`. -/
example :
    quotientFactorialIdealAlgEquiv ℤ 3 (Ideal.Quotient.mk _ (fromPoly ℤ {n | 0 < n} (1 - X))) =
        AdjoinRoot.mk _ (1 - X) ∧
      AdjoinRoot.mk (factorialPoly ℤ (3 - 1)) (1 - X) ≠ AdjoinRoot.mk _ (X - 1) := by
  refine ⟨quotientFactorialIdealAlgEquiv_mk_fromPoly 3 _, fun h ↦ ?_⟩
  rw [AdjoinRoot.mk_eq_mk] at h
  have h0 : (1 - X) - (X - 1 : ℤ[X]) ≠ 0 := fun h0 ↦ by simpa using congrArg (eval 0) h0
  have h3 := natDegree_le_of_dvd h h0
  have h1 : ((1 - X) - (X - 1 : ℤ[X])).natDegree ≤ 1 := by compute_degree
  rw [natDegree_factorialPoly] at h3
  omega

end TauCeti.Examples
