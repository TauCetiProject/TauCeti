/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Fermion
public import TauCeti.Algebra.TemperleyLieb.EvenClifford.QuadraticHamiltonian
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Fermion parity in the Majorana algebra

In the convention of A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*,
equation (9), the parity of a site is one minus twice its occupation number.
The product over sites is a self-adjoint involution implementing the grade involution
of the Clifford algebra. Thus quadratic Hamiltonians preserve the two parity sectors,
while each Majorana generator exchanges them.

The identification with the top Majorana monomial fixes the phase for orthogonal
changes of generators. The grouping into pairs follows
`CliffordAlgebra.complexVolume_eq_prod_pairs`, here for the complex sum of squares
and with a factor of `-i` per pair.
-/

public section

namespace TauCeti.TemperleyLieb

open CliffordAlgebra

/-- The ordered product of the two Majorana generators at a site. -/
noncomputable def sitePair (N : ℕ) (j : Fin N) : CliffordAlgebra (cliffordForm (2 * N)) :=
  majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) *
    majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j))

theorem sitePair_def (N : ℕ) (j : Fin N) :
    sitePair N j = majorana (2 * N) (finSumFinInterleaveEquiv N (.inl j)) *
      majorana (2 * N) (finSumFinInterleaveEquiv N (.inr j)) :=
  (rfl)

/-- The fermion parity of one site, with the even-indexed generator first. -/
noncomputable def siteParity (N : ℕ) (j : Fin N) : CliffordAlgebra (cliffordForm (2 * N)) :=
  (-Complex.I) • sitePair N j

theorem siteParity_def (N : ℕ) (j : Fin N) :
    siteParity N j = (-Complex.I) • sitePair N j :=
  (rfl)

/-- Site parity in terms of the occupation number operator. -/
theorem siteParity_eq_one_sub_two_mul (N : ℕ) (j : Fin N) :
    siteParity N j = 1 - 2 * (creation N j * annihilation N j) := by
  have h := annihilation_mul_creation_add_swap N j j
  rw [ite_eq_left rfl] at h
  rw [siteParity_def, sitePair_def, neg_smul, ← mul_smul_comm]
  rw [← annihilation_sub_creation, ← annihilation_add_creation]
  simp only [mul_sub, add_mul, annihilation_mul_self, creation_mul_self, two_mul]
  linear_combination (norm := abel) h

/-- The parity factors at any two sites commute. -/
theorem commute_siteParity (N : ℕ) (j k : Fin N) : Commute (siteParity N j) (siteParity N k) := by
  by_cases h : j = k
  · subst k
    exact Commute.refl _
  simp only [siteParity_def, sitePair_def]
  apply Commute.smul_left
  apply Commute.smul_right
  apply commute_majorana_mul_majorana_of_ne <;> simp [h]

@[simp]
theorem siteParity_mul_self (N : ℕ) (j : Fin N) : siteParity N j * siteParity N j = 1 := by
  rw [siteParity_def, sitePair_def, neg_smul, neg_mul_neg]
  exact I_smul_majorana_mul_majorana_mul_self_of_ne (by simp)

@[simp]
theorem cliffordAdjoint_siteParity (N : ℕ) (j : Fin N) :
    cliffordAdjoint (2 * N) (siteParity N j) = siteParity N j := by
  simp only [siteParity_def, sitePair_def, map_smulₛₗ, cliffordAdjoint_mul,
    cliffordAdjoint_majorana]
  rw [majorana_mul_majorana_comm_of_ne (by simp)]
  simp

/-- Total fermion parity, the ordered product of the site parities. -/
noncomputable def parityElement (N : ℕ) : CliffordAlgebra (cliffordForm (2 * N)) :=
  (List.ofFn (siteParity N)).prod

theorem parityElement_def (N : ℕ) : parityElement N = (List.ofFn (siteParity N)).prod :=
  (rfl)

@[simp]
theorem parityElement_zero : parityElement 0 = 1 := by
  simp [parityElement_def]

private theorem siteParity_prod_properties (N : ℕ) (l : List (Fin N)) :
    let p := (l.map (siteParity N)).prod
    p * p = 1 ∧ cliffordAdjoint (2 * N) p = p := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hc : Commute (siteParity N j) (l.map (siteParity N)).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact commute_siteParity N j k
    simp only [List.map_cons, List.prod_cons]
    constructor
    · rw [hc.symm.mul_mul_mul_comm, siteParity_mul_self, ih.1, one_mul]
    · rw [cliffordAdjoint_mul, ih.2, cliffordAdjoint_siteParity, hc.eq]

/-- Total fermion parity squares to one. -/
@[simp]
theorem parityElement_mul_self (N : ℕ) : parityElement N * parityElement N = 1 := by
  rw [parityElement_def, List.ofFn_eq_map]
  exact (siteParity_prod_properties N _).1

/-- Total fermion parity is self-adjoint for the analytic Clifford adjoint. -/
@[simp]
theorem cliffordAdjoint_parityElement (N : ℕ) :
    cliffordAdjoint (2 * N) (parityElement N) = parityElement N := by
  rw [parityElement_def, List.ofFn_eq_map]
  exact (siteParity_prod_properties N _).2

/-- Each factor in an ordered product of site parities contributes a phase of `-i`. -/
theorem prod_map_siteParity (N : ℕ) (l : List (Fin N)) :
    (l.map (siteParity N)).prod = (-Complex.I) ^ l.length • (l.map (sitePair N)).prod := by
  simpa only [List.length_map, List.map_map, Function.comp_def, funext (siteParity_def N)] using
    (List.smul_prod (l.map (sitePair N)) (-Complex.I)).symm

/-- The top basis monomial groups consecutive Majorana generators into site pairs. -/
theorem basis_univ_eq_prod_sitePair (N : ℕ) :
    basis (cliffordForm (2 * N)) (Pi.basisFun ℂ (Fin (2 * N))) Finset.univ =
      ((List.finRange N).map (sitePair N)).prod := by
  rw [basis_cliffordForm_eq_prod_majorana, Fin.sort_univ]
  simp only [← List.ofFn_eq_map]
  rw [List.ofFn_mul' (majorana (2 * N)), List.prod_flatten, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
  have ha (j : Fin N) : finSumFinInterleaveEquiv N (.inl j) = ⟨2 * j, by omega⟩ :=
    Fin.ext (val_finSumFinInterleaveEquiv_inl j)
  have hb (j : Fin N) : finSumFinInterleaveEquiv N (.inr j) = ⟨2 * j + 1, by omega⟩ :=
    Fin.ext (val_finSumFinInterleaveEquiv_inr j)
  simp [List.ofFn_succ, sitePair_def, ha, hb]

/-- Parity is the top Majorana monomial with phase `(-i) ^ N`. -/
theorem parityElement_eq_smul_basis (N : ℕ) :
    parityElement N = (-Complex.I) ^ N •
      basis (cliffordForm (2 * N)) (Pi.basisFun ℂ (Fin (2 * N))) Finset.univ := by
  rw [parityElement_def, List.ofFn_eq_map, prod_map_siteParity, List.length_finRange,
    basis_univ_eq_prod_sitePair]

/-- Every Majorana generator reverses total parity. -/
theorem parityElement_mul_majorana (N : ℕ) (k : Fin (2 * N)) :
    parityElement N * majorana (2 * N) k = -(majorana (2 * N) k * parityElement N) := by
  rw [parityElement_eq_smul_basis, smul_mul_assoc, basis_mul_majorana, mul_smul_comm]
  simp [pow_mul]

/-- Moving parity past any Clifford element applies the grade involution. -/
theorem parityElement_mul_eq_involute_mul {N : ℕ} (x : CliffordAlgebra (cliffordForm (2 * N))) :
    parityElement N * x = involute x * parityElement N := by
  have h (v : Fin (2 * N) → ℂ) :
      parityElement N * ι (cliffordForm (2 * N)) v =
        -(ι (cliffordForm (2 * N)) v * parityElement N) := by
    rw [← mul_neg]
    exact mul_ι_eq_ι_mul_of_forall_majorana (fun k ↦ by rw [parityElement_mul_majorana, mul_neg]) v
  simpa only [CliffordAlgebra.map_id, AlgHom.id_apply] using
    mul_eq_map_involute_mul_of_forall_ι (QuadraticMap.Isometry.id _) h x

/-- The centralizer of parity is exactly the even subalgebra. -/
theorem commute_parityElement_iff {N : ℕ} {x : CliffordAlgebra (cliffordForm (2 * N))} :
    Commute (parityElement N) x ↔ x ∈ EvenClifford (2 * N) := by
  have hu : IsUnit (parityElement N) := isUnit_mul_self_iff.mp (by simp)
  rw [Commute, SemiconjBy, parityElement_mul_eq_involute_mul, hu.mul_left_inj,
    involute_eq_self_iff, ← even_toSubmodule, Subalgebra.mem_toSubmodule, EvenClifford]

/-- Total parity is even. -/
theorem parityElement_mem_even (N : ℕ) : parityElement N ∈ EvenClifford (2 * N) :=
  commute_parityElement_iff.mp (Commute.refl _)

/-- Every quadratic Majorana Hamiltonian preserves parity. -/
theorem parityElement_commute_quadraticHamiltonian {N : ℕ}
    (A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Commute (parityElement N) (quadraticHamiltonian A) :=
  commute_parityElement_iff.mpr (quadraticHamiltonian_mem_even A)

end TauCeti.TemperleyLieb
