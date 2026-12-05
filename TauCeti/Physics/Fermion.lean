/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic

/-!
# Fermion operators from Majorana generators

On `2 * N` Majorana generators `c_0, …, c_{2N-1}` of `CliffordAlgebra (cliffordForm (2 * N))`,
site `j : Fin N` carries the pair `c_{2j}`, `c_{2j+1}`. The annihilation and creation operators
of the site are
`a_j = (c_{2j} + i c_{2j+1}) / 2` and `a_j† = (c_{2j} - i c_{2j+1}) / 2`.

## Main results

* `TauCeti.TemperleyLieb.annihilation_mul_creation_add`: `a_j a_k† + a_k† a_j = δ_jk`.
* `TauCeti.TemperleyLieb.annihilation_mul_annihilation_add`: `a_j a_k + a_k a_j = 0`.
* `TauCeti.TemperleyLieb.creation_mul_creation_add`: `a_j† a_k† + a_k† a_j† = 0`.
* `TauCeti.TemperleyLieb.cliffordAdjoint_annihilation`: `a_j†` is the analytic adjoint of `a_j`.

These are the canonical anticommutation relations [Lieb–Schultz–Mattis, (2.8)].
-/

@[expose] public section

open scoped ComplexConjugate

namespace TauCeti.TemperleyLieb

/-- The index `2j` of the first Majorana generator of site `j`. -/
def siteA {N : ℕ} (j : Fin N) : Fin (2 * N) := ⟨2 * j.val, by have := j.isLt; omega⟩

/-- The index `2j + 1` of the second Majorana generator of site `j`. -/
def siteB {N : ℕ} (j : Fin N) : Fin (2 * N) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩

@[simp]
theorem siteA_inj {N : ℕ} {j k : Fin N} : siteA j = siteA k ↔ j = k := by
  simp [siteA, Fin.ext_iff]

@[simp]
theorem siteB_inj {N : ℕ} {j k : Fin N} : siteB j = siteB k ↔ j = k := by
  simp [siteB, Fin.ext_iff]

@[simp]
theorem siteA_ne_siteB {N : ℕ} (j k : Fin N) : siteA j ≠ siteB k := by
  simp only [siteA, siteB, ne_eq, Fin.ext_iff]
  omega

@[simp]
theorem siteB_ne_siteA {N : ℕ} (j k : Fin N) : siteB j ≠ siteA k :=
  (siteA_ne_siteB k j).symm

/-- The annihilation operator `a_j = (c_{2j} + i c_{2j+1}) / 2` of site `j`. -/
noncomputable def annihilation (N : ℕ) (j : Fin N) : CliffordAlgebra (cliffordForm (2 * N)) :=
  (1 / 2 : ℂ) • (majorana (2 * N) (siteA j) + Complex.I • majorana (2 * N) (siteB j))

/-- The creation operator `a_j† = (c_{2j} - i c_{2j+1}) / 2` of site `j`. -/
noncomputable def creation (N : ℕ) (j : Fin N) : CliffordAlgebra (cliffordForm (2 * N)) :=
  (1 / 2 : ℂ) • (majorana (2 * N) (siteA j) - Complex.I • majorana (2 * N) (siteB j))

/-- The creation operator is the analytic adjoint of the annihilation operator. -/
theorem cliffordAdjoint_annihilation (N : ℕ) (j : Fin N) :
    cliffordAdjoint (2 * N) (annihilation N j) = creation N j := by
  simp [annihilation, creation, map_add, sub_eq_add_neg, Complex.conj_I, map_ofNat]

/-- The annihilation operator is the analytic adjoint of the creation operator. -/
theorem cliffordAdjoint_creation (N : ℕ) (j : Fin N) :
    cliffordAdjoint (2 * N) (creation N j) = annihilation N j := by
  rw [← cliffordAdjoint_annihilation, cliffordAdjoint_cliffordAdjoint]

/-- Expansion of the anticommutator of `s (x + u y)` and `s (x' + u' y')` in generator
anticommutators. -/
private theorem smul_add_smul_anticomm {A : Type*} [Ring A] [Algebra ℂ A]
    (s u u' : ℂ) (x y x' y' : A) :
    (s • (x + u • y)) * (s • (x' + u' • y')) + (s • (x' + u' • y')) * (s • (x + u • y)) =
      (s * s) • ((x * x' + x' * x) + u' • (x * y' + y' * x) + u • (y * x' + x' * y) +
        (u * u') • (y * y' + y' * y)) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  module

/-- The canonical anticommutation relation `a_j a_k† + a_k† a_j = δ_jk`. -/
theorem annihilation_mul_creation_add (N : ℕ) (j k : Fin N) :
    annihilation N j * creation N k + creation N k * annihilation N j =
      if j = k then 1 else 0 := by
  have hc : creation N k = (1 / 2 : ℂ) •
      (majorana (2 * N) (siteA k) + (-Complex.I) • majorana (2 * N) (siteB k)) := by
    rw [creation, neg_smul, ← sub_eq_add_neg]
  have h2 : (2 : CliffordAlgebra (cliffordForm (2 * N))) = (2 : ℂ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  rw [hc, annihilation, smul_add_smul_anticomm,
    majorana_mul_majorana_add_swap_of_ne (siteA_ne_siteB j k),
    majorana_mul_majorana_add_swap_of_ne (siteB_ne_siteA j k)]
  split_ifs with h
  · subst h
    simp only [majorana_mul_self, one_add_one_eq_two, smul_zero, add_zero, h2, smul_smul,
      ← add_smul]
    convert one_smul ℂ (1 : CliffordAlgebra (cliffordForm (2 * N))) using 2
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · rw [majorana_mul_majorana_add_swap_of_ne (siteA_inj.not.mpr h),
      majorana_mul_majorana_add_swap_of_ne (siteB_inj.not.mpr h)]
    simp

/-- The canonical anticommutation relation `a_j a_k + a_k a_j = 0`. -/
theorem annihilation_mul_annihilation_add (N : ℕ) (j k : Fin N) :
    annihilation N j * annihilation N k + annihilation N k * annihilation N j = 0 := by
  have h2 : (2 : CliffordAlgebra (cliffordForm (2 * N))) = (2 : ℂ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  rw [annihilation, annihilation, smul_add_smul_anticomm,
    majorana_mul_majorana_add_swap_of_ne (siteA_ne_siteB j k),
    majorana_mul_majorana_add_swap_of_ne (siteB_ne_siteA j k)]
  by_cases h : j = k
  · subst h
    simp only [majorana_mul_self, one_add_one_eq_two, smul_zero, add_zero, h2, smul_smul,
      ← add_smul]
    convert zero_smul ℂ (1 : CliffordAlgebra (cliffordForm (2 * N))) using 2
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · rw [majorana_mul_majorana_add_swap_of_ne (siteA_inj.not.mpr h),
      majorana_mul_majorana_add_swap_of_ne (siteB_inj.not.mpr h)]
    simp

/-- The canonical anticommutation relation `a_j† a_k† + a_k† a_j† = 0`. -/
theorem creation_mul_creation_add (N : ℕ) (j k : Fin N) :
    creation N j * creation N k + creation N k * creation N j = 0 := by
  have h := congrArg (cliffordAdjoint (2 * N)) (annihilation_mul_annihilation_add N k j)
  simpa [map_add, cliffordAdjoint_mul, cliffordAdjoint_annihilation] using h

end TauCeti.TemperleyLieb
