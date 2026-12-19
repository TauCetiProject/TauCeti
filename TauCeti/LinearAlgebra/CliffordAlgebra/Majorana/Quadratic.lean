/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Basic.Complex.BigOperators

/-!
# Quadratic Majorana Hamiltonians

A real matrix `A` determines the Clifford element `H_A = (I / 4) ∑ j k, A j k • (c_j c_k)`.
Every such element is even. For skew-symmetric `A` it is self-adjoint for the analytic adjoint.
Its commutator with `c(v) = ∑ j, v j • c_j` is `I • c(A v)`, so its action on vectors recovers
`A` and, in particular, determines the Hamiltonian's coefficients uniquely.

The generators and analytic adjoint are those of
`TauCeti.Algebra.TemperleyLieb.EvenClifford.Basic`; the product commutator is
`CliffordAlgebra.ι_mul_ι_lie_ι`.

The normalization and sign follow A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*,
Physics-Uspekhi 44 (2001), suppl., 131–136, equations (1)–(3).
-/

public section

open Finset
open scoped Matrix
open TauCeti.TemperleyLieb

attribute [local instance] LieRing.ofAssociativeRing

namespace TauCeti

/-- The Clifford vector with real coordinates `v` in the Majorana generators. -/
noncomputable def majoranaVector (m : ℕ) (v : Fin m → ℝ) :
    CliffordAlgebra (cliffordForm m) :=
  ∑ j, (v j : ℂ) • majorana m j

/-- The coordinate expansion of a real Majorana vector. -/
theorem majoranaVector_def (m : ℕ) (v : Fin m → ℝ) :
    majoranaVector m v = ∑ j, (v j : ℂ) • majorana m j := (rfl)

/-- The zero vector has zero Clifford image. -/
@[simp]
theorem majoranaVector_zero (m : ℕ) : majoranaVector m 0 = 0 := by
  simp [majoranaVector_def]

/-- Majorana vectors respect addition of real coordinates. -/
@[simp]
theorem majoranaVector_add (m : ℕ) (v w : Fin m → ℝ) :
    majoranaVector m (v + w) = majoranaVector m v + majoranaVector m w := by
  simp [majoranaVector_def, add_smul, sum_add_distrib]

/-- Scaling real coordinates scales the Clifford vector by the corresponding complex scalar. -/
@[simp]
theorem majoranaVector_smul (m : ℕ) (r : ℝ) (v : Fin m → ℝ) :
    majoranaVector m (r • v) = (r : ℂ) • majoranaVector m v := by
  simp only [majoranaVector_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    smul_sum, smul_smul]

/-- A real coordinate vector gives the corresponding scaled Majorana generator. -/
@[simp]
theorem majoranaVector_single (m : ℕ) (j : Fin m) (r : ℝ) :
    majoranaVector m (Pi.single j r) = (r : ℂ) • majorana m j := by
  simp [majoranaVector_def, Pi.single_apply]

/-- A real Majorana vector is the canonical Clifford embedding of its complex coordinates. -/
theorem majoranaVector_eq_ι (m : ℕ) (v : Fin m → ℝ) :
    majoranaVector m v = CliffordAlgebra.ι (cliffordForm m) (fun j ↦ (v j : ℂ)) :=
  (ι_cliffordForm_eq_sum_majorana m _).symm

/-- The real coordinates of a Majorana vector are uniquely determined. -/
theorem majoranaVector_injective (m : ℕ) : Function.Injective (majoranaVector m) := by
  intro v w h
  rw [majoranaVector_eq_ι, majoranaVector_eq_ι] at h
  have h' := CliffordAlgebra.ι_injective (cliffordForm m) h
  funext j
  exact Complex.ofReal_injective (congrFun h' j)

/-- A real Majorana vector is fixed by the analytic adjoint. -/
@[simp]
theorem cliffordAdjoint_majoranaVector (m : ℕ) (v : Fin m → ℝ) :
    cliffordAdjoint m (majoranaVector m v) = majoranaVector m v := by
  simp [majoranaVector_def]

end TauCeti

namespace Matrix

open TauCeti

variable {m : ℕ}

/-- The quadratic Majorana Hamiltonian associated to a real coefficient matrix.
For a skew-symmetric matrix this is self-adjoint for `cliffordAdjoint`. -/
noncomputable def quadraticHamiltonian (A : Matrix (Fin m) (Fin m) ℝ) :
    CliffordAlgebra (cliffordForm m) :=
  (Complex.I / 4) • ∑ j, ∑ k, (A j k : ℂ) • (majorana m j * majorana m k)

/-- The coefficient formula for the quadratic Majorana Hamiltonian. -/
theorem quadraticHamiltonian_def (A : Matrix (Fin m) (Fin m) ℝ) :
    A.quadraticHamiltonian =
      (Complex.I / 4) • ∑ j, ∑ k, (A j k : ℂ) • (majorana m j * majorana m k) := (rfl)

/-- Zero coefficients give the zero Hamiltonian. -/
@[simp]
theorem quadraticHamiltonian_zero :
    (0 : Matrix (Fin m) (Fin m) ℝ).quadraticHamiltonian = 0 := by
  simp [quadraticHamiltonian_def]

/-- Quadratic Hamiltonians depend additively on their coefficients. -/
@[simp]
theorem quadraticHamiltonian_add (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A + B).quadraticHamiltonian = A.quadraticHamiltonian + B.quadraticHamiltonian := by
  simp [quadraticHamiltonian_def, add_smul, sum_add_distrib, smul_add]

/-- Scaling real coefficients scales the quadratic Hamiltonian by the same scalar. -/
@[simp]
theorem quadraticHamiltonian_smul (r : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (r • A).quadraticHamiltonian = (r : ℂ) • A.quadraticHamiltonian := by
  simp only [quadraticHamiltonian_def, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_smul, ← smul_sum]
  rw [smul_comm]

/-- Every quadratic Majorana Hamiltonian belongs to the even Clifford subalgebra. -/
theorem quadraticHamiltonian_mem_even (A : Matrix (Fin m) (Fin m) ℝ) :
    A.quadraticHamiltonian ∈ CliffordAlgebra.even (cliffordForm m) := by
  rw [quadraticHamiltonian_def]
  exact Subalgebra.smul_mem _ (sum_mem fun j _ ↦ sum_mem fun k _ ↦
    Subalgebra.smul_mem _ (majorana_mul_majorana_mem_even m j k) _) _

/-- The analytic adjoint of a quadratic Hamiltonian negates and transposes its coefficients. -/
@[simp]
theorem cliffordAdjoint_quadraticHamiltonian (A : Matrix (Fin m) (Fin m) ℝ) :
    cliffordAdjoint m A.quadraticHamiltonian = (-Aᵀ).quadraticHamiltonian := by
  simp only [quadraticHamiltonian_def, map_smulₛₗ, map_sum, cliffordAdjoint_mul,
    cliffordAdjoint_majorana, Complex.conj_ofReal]
  rw [sum_comm]
  simp [smul_sum, map_ofNat, neg_div, neg_smul, sum_neg_distrib]

/-- A skew-symmetric coefficient matrix gives a self-adjoint quadratic Hamiltonian. -/
theorem cliffordAdjoint_quadraticHamiltonian_of_transpose_eq_neg
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) :
    cliffordAdjoint m A.quadraticHamiltonian = A.quadraticHamiltonian := by
  simp [cliffordAdjoint_quadraticHamiltonian, hA]

/-- The commutator of a skew quadratic Hamiltonian with a Majorana generator reads a column
of its coefficient matrix. -/
theorem quadraticHamiltonian_lie_majorana
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) (k : Fin m) :
    ⁅A.quadraticHamiltonian, majorana m k⁆ =
      Complex.I • ∑ j, (A j k : ℂ) • majorana m j := by
  have hskew (i j : Fin m) : A j i = -A i j := congrFun (congrFun hA i) j
  have hp (i j : Fin m) :
      QuadraticMap.polar (cliffordForm m) (Pi.single i 1) (Pi.single j 1) =
        if i = j then 2 else 0 := by
    by_cases h : i = j
    · subst j
      simp [QuadraticMap.polar_self]
    · simp [h, (isOrtho_cliffordForm_single h 1 1).polar_eq_zero]
  have hpair (i j : Fin m) :
      ⁅majorana m i * majorana m j, majorana m k⁆ =
        (if j = k then (2 : ℂ) • majorana m i else 0) -
          (if i = k then (2 : ℂ) • majorana m j else 0) := by
    simp only [majorana_def, CliffordAlgebra.ι_mul_ι_lie_ι, hp, map_sub, map_smul]
    split_ifs <;> simp
  rw [quadraticHamiltonian_def, smul_lie]
  simp only [sum_lie, smul_lie, hpair, smul_sub, sum_sub_distrib, smul_ite, smul_zero]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  have hrow : (∑ j, (A k j : ℂ) • (2 : ℂ) • majorana m j) =
      -(∑ j, (A j k : ℂ) • (2 : ℂ) • majorana m j) := by
    simp only [hskew _ k, Complex.ofReal_neg, neg_smul, sum_neg_distrib]
  rw [hrow, smul_neg, sub_neg_eq_add, ← two_smul ℂ]
  simp only [smul_sum, smul_smul]
  apply sum_congr rfl
  intro j _
  congr 1
  ring

/-- The commutator with a real Majorana vector is `I • c(A v)`. -/
theorem quadraticHamiltonian_lie_majoranaVector
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = -A) (v : Fin m → ℝ) :
    ⁅A.quadraticHamiltonian, majoranaVector m v⁆ =
      Complex.I • majoranaVector m (A *ᵥ v) := by
  simp only [majoranaVector_def, lie_sum, lie_smul, quadraticHamiltonian_lie_majorana A hA,
    smul_sum, smul_smul, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  congr 1
  ring

/-- Quadratic Majorana Hamiltonians uniquely determine their skew-symmetric real coefficients. -/
theorem quadraticHamiltonian_injective :
    Function.Injective (fun A : {A : Matrix (Fin m) (Fin m) ℝ // Aᵀ = -A} ↦
      A.val.quadraticHamiltonian) := by
  intro A B h
  apply Subtype.ext
  ext i k
  have hc := congrArg (fun H ↦ ⁅H, majorana m k⁆) h
  rw [quadraticHamiltonian_lie_majorana _ A.property,
    quadraticHamiltonian_lie_majorana _ B.property] at hc
  have hv : majoranaVector m (fun j ↦ A.val j k) =
      majoranaVector m (fun j ↦ B.val j k) :=
    (smul_right_injective _ Complex.I_ne_zero) hc
  exact congrFun (majoranaVector_injective m hv) i

end Matrix
