/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic
public import TauCeti.Data.Fin.Sum

/-!
# Fermion operators from Majorana generators

On `2 * N` Majorana generators `c_0, …, c_{2N-1}` of `CliffordAlgebra (cliffordForm (2 * N))`,
site `j : Fin N` carries the pair `c_{2j}`, `c_{2j+1}`, indexed as
`finSumFinInterleaveEquiv N (.inl j)` and `finSumFinInterleaveEquiv N (.inr j)`. The annihilation
and creation operators of the site are
`a_j = (c_{2j} + i c_{2j+1}) / 2` and `a_j† = (c_{2j} - i c_{2j+1}) / 2`, following the Majorana
convention of [Kit, (1)–(2)].

These operators give the fermion (canonical anticommutation relation) presentation of the Majorana
Clifford algebra. They are what is needed to rewrite a quadratic Majorana Hamiltonian in the
fermion form `∑ h_jk a_j† a_k + …`, and to express the parity of site `j` as `1 - 2 a_j† a_j`.
The inverse relations are `c_{2j} = a_j + a_j†` and `c_{2j+1} = (a_j - a_j†) / i` [Kit, (1)–(2)].

## Main results

* `TauCeti.TemperleyLieb.annihilation_mul_creation_add_swap`: `a_j a_k† + a_k† a_j = δ_jk`.
* `TauCeti.TemperleyLieb.annihilation_mul_annihilation_add_swap`: `a_j a_k + a_k a_j = 0`.
* `TauCeti.TemperleyLieb.creation_mul_creation_add_swap`: `a_j† a_k† + a_k† a_j† = 0`.
* `TauCeti.TemperleyLieb.annihilation_mul_self`, `TauCeti.TemperleyLieb.creation_mul_self`:
  `a_j a_j = 0` and `a_j† a_j† = 0`.
* `TauCeti.TemperleyLieb.cliffordAdjoint_annihilation`: `a_j†` is the analytic adjoint of `a_j`.
* `TauCeti.TemperleyLieb.annihilation_add_creation`,
  `TauCeti.TemperleyLieb.annihilation_sub_creation`: the Majorana generators in terms of
  `a_j` and `a_j†`.

These are the canonical anticommutation relations [LSM, (2.8)].

## References

* [Kit] A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*, Physics-Uspekhi 44 (2001),
  suppl., 131–136, arXiv:cond-mat/0010440.
* [LSM] E. H. Lieb, T. Schultz and D. Mattis, *Two soluble models of an antiferromagnetic chain*,
  Ann. Physics 16 (1961), 407–466.
-/

public section

open scoped ComplexConjugate

namespace TauCeti.TemperleyLieb

/-- The annihilation operator `a_j = (c_{2j} + i c_{2j+1}) / 2` of site `j` [Kit, (1)–(2)]. -/
noncomputable def annihilation (N : ℕ) (j : Fin N) : CliffordAlgebra (cliffordForm (2 * N)) :=
  (1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) +
    Complex.I • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j)))

/-- The creation operator `a_j† = (c_{2j} - i c_{2j+1}) / 2` of site `j` [Kit, (1)–(2)]. -/
noncomputable def creation (N : ℕ) (j : Fin N) : CliffordAlgebra (cliffordForm (2 * N)) :=
  (1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) -
    Complex.I • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j)))

/-- Unfolding `annihilation` in terms of the Majorana generators. -/
theorem annihilation_def (N : ℕ) (j : Fin N) :
    annihilation N j = (1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) +
      Complex.I • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j))) :=
  (rfl)

/-- Unfolding `creation` in terms of the Majorana generators. -/
theorem creation_def (N : ℕ) (j : Fin N) :
    creation N j = (1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) -
      Complex.I • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j))) :=
  (rfl)

/-- The creation operator is the analytic adjoint of the annihilation operator. -/
@[simp]
theorem cliffordAdjoint_annihilation (N : ℕ) (j : Fin N) :
    cliffordAdjoint (2 * N) (annihilation N j) = creation N j := by
  simp [annihilation, creation, map_add, sub_eq_add_neg, Complex.conj_I, map_ofNat]

/-- The annihilation operator is the analytic adjoint of the creation operator. -/
@[simp]
theorem cliffordAdjoint_creation (N : ℕ) (j : Fin N) :
    cliffordAdjoint (2 * N) (creation N j) = annihilation N j := by
  rw [← cliffordAdjoint_annihilation, cliffordAdjoint_cliffordAdjoint]

/-- The even Majorana generator of site `j` is `a_j + a_j†` [Kit, (1)–(2)]. -/
theorem annihilation_add_creation (N : ℕ) (j : Fin N) :
    annihilation N j + creation N j = majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) := by
  simp only [annihilation_def, creation_def]
  module

/-- The odd Majorana generator of site `j` satisfies `a_j - a_j† = i c_{2j+1}` [Kit, (1)–(2)]. -/
theorem annihilation_sub_creation (N : ℕ) (j : Fin N) :
    annihilation N j - creation N j =
      Complex.I • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j)) := by
  simp only [annihilation_def, creation_def]
  module

/-- Expansion of the anticommutator of `s (x + u y)` and `s (x' + u' y')` in generator
anticommutators. -/
private theorem smul_add_smul_anticomm {A : Type*} [Ring A] [Algebra ℂ A]
    (s u u' : ℂ) (x y x' y' : A) :
    (s • (x + u • y)) * (s • (x' + u' • y')) + (s • (x' + u' • y')) * (s • (x + u • y)) =
      (s * s) • ((x * x' + x' * x) + u' • (x * y' + y' * x) + u • (y * x' + x' * y) +
        (u * u') • (y * y' + y' * y)) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  module

/-- The anticommutator of `(c_{2j} + u c_{2j+1}) / 2` and `(c_{2k} + u' c_{2k+1}) / 2`, for any
complex coefficients `u` and `u'`, is `δ_jk (1 + u u') / 2`. -/
private theorem anticomm_half_add_smul (N : ℕ) (u u' : ℂ) (j k : Fin N) :
    ((1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) +
        u • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j)))) *
      ((1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl k)) +
        u' • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr k)))) +
    ((1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl k)) +
        u' • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr k)))) *
      ((1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) +
        u • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j)))) =
      if j = k then ((1 + u * u') / 2 : ℂ) • (1 : CliffordAlgebra (cliffordForm (2 * N)))
      else 0 := by
  have h2 : (2 : CliffordAlgebra (cliffordForm (2 * N))) = (2 : ℂ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  rw [smul_add_smul_anticomm]
  simp only [majorana_mul_majorana_add_swap, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq,
    Sum.inl.injEq, Sum.inr.injEq, ite_false, smul_zero, add_zero]
  split_ifs
  · rw [h2]
    module
  · simp

/-- The canonical anticommutation relation `a_j a_k† + a_k† a_j = δ_jk`. -/
theorem annihilation_mul_creation_add_swap (N : ℕ) (j k : Fin N) :
    annihilation N j * creation N k + creation N k * annihilation N j =
      if j = k then 1 else 0 := by
  have hc : creation N k = (1 / 2 : ℂ) • (majorana (2 * N) (finSumFinInterleaveEquiv N (.inl k)) +
      (-Complex.I) • majorana (2 * N) (finSumFinInterleaveEquiv N (.inr k))) := by
    rw [creation_def, neg_smul, ← sub_eq_add_neg]
  rw [hc, annihilation_def, anticomm_half_add_smul]
  split_ifs
  · have : (1 + Complex.I * -Complex.I) / 2 = 1 := by
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    rw [this, one_smul]
  · rfl

/-- The canonical anticommutation relation `a_j a_k + a_k a_j = 0`. -/
theorem annihilation_mul_annihilation_add_swap (N : ℕ) (j k : Fin N) :
    annihilation N j * annihilation N k + annihilation N k * annihilation N j = 0 := by
  rw [annihilation_def, annihilation_def, anticomm_half_add_smul]
  split_ifs
  · have : (1 + Complex.I * Complex.I) / 2 = 0 := by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    rw [this, zero_smul]
  · rfl

/-- The canonical anticommutation relation `a_j† a_k† + a_k† a_j† = 0`. -/
theorem creation_mul_creation_add_swap (N : ℕ) (j k : Fin N) :
    creation N j * creation N k + creation N k * creation N j = 0 := by
  have h := congrArg (cliffordAdjoint (2 * N)) (annihilation_mul_annihilation_add_swap N k j)
  simpa [map_add, cliffordAdjoint_mul] using h

/-- The annihilation operator is nilpotent: `a_j a_j = 0`. -/
@[simp]
theorem annihilation_mul_self (N : ℕ) (j : Fin N) : annihilation N j * annihilation N j = 0 := by
  have h := annihilation_mul_annihilation_add_swap N j j
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- The creation operator is nilpotent: `a_j† a_j† = 0`. -/
@[simp]
theorem creation_mul_self (N : ℕ) (j : Fin N) : creation N j * creation N j = 0 := by
  have h := creation_mul_creation_add_swap N j j
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

end TauCeti.TemperleyLieb
