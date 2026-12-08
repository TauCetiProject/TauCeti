/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-!
# The total-degree grading of the quantum plane

For any parameter in a commutative semiring, the monomials `y^j x^k` of total degree `j + k`
span a homogeneous submodule. Its degree-`n` basis is indexed by `Fin (n + 1)`, with vector
`y^j x^(n - j)`. Multiplication adds the total degrees even when the parameter is zero.

The finite indexing uses the native equivalence between the natural antidiagonal and
`Fin (n + 1)`. No invertibility or nontriviality assumption is needed for these constructions.
-/

public noncomputable section

namespace TauCeti.QuantumPlane

open scoped DirectSum

variable {R : Type*} [CommSemiring R] (q : R)

/-- The homogeneous component of total degree `n` in the quantum plane. -/
def homogeneousSubmodule (n : ℕ) : Submodule R (QuantumPlane q) :=
  Submodule.span R (Set.range fun p : Finset.antidiagonal n => basis q p)

/-- A monomial belongs to the homogeneous component indexed by its total degree. -/
theorem basis_mem_homogeneousSubmodule (j k : ℕ) :
    basis q (j, k) ∈ homogeneousSubmodule q (j + k) :=
  Submodule.subset_span ⟨⟨(j, k), Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩

/-- The degree-`n` monomial basis, indexed by the exponent of `y`. -/
def homogeneousBasis (n : ℕ) : Module.Basis (Fin (n + 1)) R (homogeneousSubmodule q n) :=
  (Module.Basis.span ((basis q).linearIndependent.comp
    (fun p : Finset.antidiagonal n => (p : ℕ × ℕ)) Subtype.val_injective)).reindex
      (Finset.Nat.antidiagonalEquivFin n)

/-- The `j`th homogeneous basis vector is the ordered monomial `y^j x^(n - j)`. -/
@[simp]
theorem coe_homogeneousBasis (n : ℕ) (j : Fin (n + 1)) :
    (homogeneousBasis q n j : QuantumPlane q) = y q ^ (j : ℕ) * x q ^ (n - j) := by
  unfold homogeneousBasis homogeneousSubmodule
  rw [Module.Basis.reindex_apply, Module.Basis.coe_span_apply]
  exact basis_apply q (j : ℕ) (n - j)

/-- Multiplication of homogeneous elements adds their total degrees. -/
theorem mul_mem_homogeneousSubmodule {n m : ℕ} {a b : QuantumPlane q}
    (ha : a ∈ homogeneousSubmodule q n) (hb : b ∈ homogeneousSubmodule q m) :
    a * b ∈ homogeneousSubmodule q (n + m) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨⟨j, k⟩, hjk⟩, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨⟨s, t⟩, hst⟩, rfl⟩ := hb
      rw [basis_mul_basis]
      apply Submodule.smul_mem
      have hjk' := Finset.mem_antidiagonal.mp hjk
      have hst' := Finset.mem_antidiagonal.mp hst
      have hsum : (j + s) + (k + t) = n + m := by omega
      simpa only [hsum] using basis_mem_homogeneousSubmodule q (j + s) (k + t)
    | zero => simp
    | add b c _ _ hb hc =>
      rw [mul_add]
      exact (homogeneousSubmodule q _).add_mem hb hc
    | smul r b _ hb =>
      rw [mul_smul_comm]
      exact (homogeneousSubmodule q _).smul_mem r hb
  | zero => simp
  | add a c _ _ ha hc =>
    rw [add_mul]
    exact (homogeneousSubmodule q _).add_mem ha hc
  | smul r a _ ha =>
    rw [smul_mul_assoc]
    exact (homogeneousSubmodule q _).smul_mem r ha

private def homogeneousDecompose :
    QuantumPlane q →ₗ[R] ⨁ n : ℕ, homogeneousSubmodule q n :=
  (basis q).constr R fun p => DirectSum.of (fun n => homogeneousSubmodule q n)
    (p.1 + p.2) ⟨basis q p, basis_mem_homogeneousSubmodule q p.1 p.2⟩

private theorem homogeneousDecompose_basis (j k : ℕ) :
    homogeneousDecompose q (basis q (j, k)) =
      DirectSum.of (fun n => homogeneousSubmodule q n) (j + k)
        ⟨basis q (j, k), basis_mem_homogeneousSubmodule q j k⟩ :=
  (basis q).constr_basis R _ (j, k)

private theorem homogeneousDecompose_comp_subtype (n : ℕ) :
    (homogeneousDecompose q).comp (homogeneousSubmodule q n).subtype =
      DirectSum.lof R ℕ (fun n => homogeneousSubmodule q n) n := by
  apply (homogeneousBasis q n).ext
  intro j
  have hj : (j : ℕ) + (n - j) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  have hb : (homogeneousBasis q n j : QuantumPlane q) = basis q (j, n - j) :=
    (coe_homogeneousBasis q n j).trans (basis_apply q (j : ℕ) (n - j)).symm
  rw [LinearMap.comp_apply]
  change homogeneousDecompose q (homogeneousBasis q n j : QuantumPlane q) =
    DirectSum.of (fun n => homogeneousSubmodule q n) n (homogeneousBasis q n j)
  rw [hb, homogeneousDecompose_basis]
  have hof (s : ℕ) (v : homogeneousSubmodule q s) (hs : s = n)
      (hv : (v : QuantumPlane q) = homogeneousBasis q n j) :
      DirectSum.of (fun n => homogeneousSubmodule q n) s v =
        DirectSum.of (fun n => homogeneousSubmodule q n) n (homogeneousBasis q n j) := by
    subst s
    exact congrArg (DirectSum.of (fun n => homogeneousSubmodule q n) n) (Subtype.ext hv)
  exact hof _ _ hj hb.symm

private theorem homogeneousDecompose_leftInverse :
    (DirectSum.coeLinearMap (homogeneousSubmodule q)).comp (homogeneousDecompose q) =
      LinearMap.id := by
  apply (basis q).ext
  rintro ⟨j, k⟩
  simp only [LinearMap.comp_apply, homogeneousDecompose_basis, DirectSum.coeLinearMap_of,
    LinearMap.id_apply]

private theorem homogeneousDecompose_rightInverse :
    (homogeneousDecompose q).comp (DirectSum.coeLinearMap (homogeneousSubmodule q)) =
      LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  have h := DFunLike.congr_fun (homogeneousDecompose_comp_subtype q n) x
  change homogeneousDecompose q (x : QuantumPlane q) =
    DirectSum.lof R ℕ (fun n => homogeneousSubmodule q n) n x at h
  simpa only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply] using
    h

/-- The quantum plane is graded by total degree, with finite monomial bases in each degree. -/
instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule q) where
  one_mem := by
    simpa only [zero_add, basis_zero_zero] using basis_mem_homogeneousSubmodule q 0 0
  mul_mem := by
    intro n m a b ha hb
    exact mul_mem_homogeneousSubmodule q ha hb
  toDecomposition := DirectSum.Decomposition.ofLinearMap (homogeneousSubmodule q)
    ((basis q).constr R fun p => DirectSum.of (fun n => homogeneousSubmodule q n)
      (p.1 + p.2) ⟨basis q p, basis_mem_homogeneousSubmodule q p.1 p.2⟩)
    (by exact homogeneousDecompose_leftInverse q)
    (by exact homogeneousDecompose_rightInverse q)

end TauCeti.QuantumPlane
