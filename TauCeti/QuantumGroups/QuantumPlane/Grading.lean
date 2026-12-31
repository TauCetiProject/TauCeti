/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.DirectSum.Internal

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The total-degree grading of the quantum plane

For any parameter in a commutative semiring, the monomials `y^j x^k` of total degree `j + k`
span a homogeneous submodule. Its degree-`n` basis is indexed by `Fin (n + 1)`, with vector
`y^j x^(n - j)`. Multiplication adds the total degrees even when the parameter is zero.

The finite indexing uses the native equivalence between the natural antidiagonal and
`Fin (n + 1)`. No invertibility or nontriviality assumption is needed for these constructions.

`mem_homogeneousSubmodule_iff` characterizes a component by its monomial coefficients.
Over a semiring with the strong rank condition, `finrank_homogeneousSubmodule` gives the rank
`n + 1` of the degree-`n` component.
`decompose_basis` computes the direct-sum decomposition of a monomial; the two generators
belong to degree one by `x_mem_homogeneousSubmodule` and `y_mem_homogeneousSubmodule`.
`map_mem_homogeneousSubmodule` shows that a linear endomorphism preserves the total degree if it
does so on the monomials.
-/

public noncomputable section

open scoped DirectSum

namespace TauCeti.QuantumPlane

variable {R : Type*} [CommSemiring R] (q : R)

/-- The homogeneous component of total degree `n` in the quantum plane. -/
def homogeneousSubmodule (n : ℕ) : Submodule R (QuantumPlane q) :=
  Submodule.span R (Set.range fun p : Finset.antidiagonal n => basis q p)

/-- The homogeneous component is the span of the fiber of the total-degree map. -/
theorem homogeneousSubmodule_eq_span (n : ℕ) :
    homogeneousSubmodule q n =
      Submodule.span R (basis q '' {p : ℕ × ℕ | p.1 + p.2 = n}) := by
  unfold homogeneousSubmodule
  congr 1
  -- Coercing the antidiagonal subtype gives exactly the fiber of total degree `n`.
  change Set.range ((basis q) ∘ (Subtype.val : Finset.antidiagonal n → ℕ × ℕ)) = _
  rw [Set.range_comp, Subtype.range_coe_subtype]
  simp only [Finset.mem_antidiagonal]

/-- Homogeneity means that every nonzero monomial coefficient has the given degree. -/
theorem mem_homogeneousSubmodule_iff (n : ℕ) (a : QuantumPlane q) :
    a ∈ homogeneousSubmodule q n ↔
      ∀ p, (basis q).repr a p ≠ 0 → p.1 + p.2 = n := by
  rw [homogeneousSubmodule_eq_span, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq]

/-- A monomial belongs to the homogeneous component indexed by its total degree. -/
theorem basis_mem_homogeneousSubmodule (j k : ℕ) :
    basis q (j, k) ∈ homogeneousSubmodule q (j + k) :=
  Submodule.subset_span ⟨⟨(j, k), Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩

/-- A linear endomorphism preserves the total degree if it does so on the monomials. -/
theorem map_mem_homogeneousSubmodule {T : Module.End R (QuantumPlane q)}
    (hT : ∀ j k, T (basis q (j, k)) ∈ homogeneousSubmodule q (j + k)) {n : ℕ}
    {a : QuantumPlane q} (ha : a ∈ homogeneousSubmodule q n) :
    T a ∈ homogeneousSubmodule q n := by
  rw [homogeneousSubmodule_eq_span] at ha
  refine (Submodule.span_le (p := (homogeneousSubmodule q n).comap T)).mpr ?_ ha
  rintro _ ⟨⟨j, k⟩, rfl, rfl⟩
  exact hT j k

/-- The degree-`n` monomial basis, indexed by the exponent of `y`. -/
def homogeneousBasis (n : ℕ) : Module.Basis (Fin (n + 1)) R (homogeneousSubmodule q n) :=
  (((basis q).spanImageFiber (fun p => p.1 + p.2) n).reindex
    ((Equiv.subtypeEquivRight fun _ => Finset.mem_antidiagonal.symm).trans
      (Finset.Nat.antidiagonalEquivFin n))).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_span q n).symm)

/-- The `j`th homogeneous basis vector is the member `(j, n - j)` of the monomial basis. -/
theorem coe_homogeneousBasis_eq_basis (n : ℕ) (j : Fin (n + 1)) :
    (homogeneousBasis q n j : QuantumPlane q) = basis q (j, n - j) := by
  simp only [homogeneousBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    LinearEquiv.coe_ofEq_apply, Module.Basis.spanImageFiber_apply]
  -- The inverse antidiagonal equivalence has pair `(j, n - j)`; the subtype equivalence
  -- only changes its membership proof, leaving this pair unchanged.
  rfl

/-- The `j`th homogeneous basis vector is the ordered monomial `y^j x^(n - j)`. -/
@[simp]
theorem coe_homogeneousBasis (n : ℕ) (j : Fin (n + 1)) :
    (homogeneousBasis q n j : QuantumPlane q) = y q ^ (j : ℕ) * x q ^ (n - j) := by
  rw [coe_homogeneousBasis_eq_basis, basis_apply]

instance (n : ℕ) : Module.Free R (homogeneousSubmodule q n) :=
  .of_basis (homogeneousBasis q n)

instance (n : ℕ) : Module.Finite R (homogeneousSubmodule q n) :=
  .of_basis (homogeneousBasis q n)

/-- Over a semiring with the strong rank condition, the homogeneous component of degree `n` has rank
`n + 1`. -/
@[simp]
theorem finrank_homogeneousSubmodule [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (homogeneousSubmodule q n) = n + 1 := by
  simpa using Module.finrank_eq_card_basis (homogeneousBasis q n)

/-- Multiplication of homogeneous elements adds their total degrees. -/
theorem mul_mem_homogeneousSubmodule {n m : ℕ} {a b : QuantumPlane q}
    (ha : a ∈ homogeneousSubmodule q n) (hb : b ∈ homogeneousSubmodule q m) :
    a * b ∈ homogeneousSubmodule q (n + m) := by
  have hmul : homogeneousSubmodule q n * homogeneousSubmodule q m ≤
      homogeneousSubmodule q (n + m) := by
    rw [homogeneousSubmodule, homogeneousSubmodule, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨⟨j, k⟩, hjk⟩, rfl⟩, _, ⟨⟨⟨s, t⟩, hst⟩, rfl⟩, rfl⟩
    -- A generator of the span product is the product of these two basis vectors.
    change basis q (j, k) * basis q (s, t) ∈ homogeneousSubmodule q (n + m)
    rw [basis_mul_basis]
    apply Submodule.smul_mem
    have hjk' := Finset.mem_antidiagonal.mp hjk
    have hst' := Finset.mem_antidiagonal.mp hst
    have hsum : (j + s) + (k + t) = n + m := by omega
    simpa only [hsum] using basis_mem_homogeneousSubmodule q (j + s) (k + t)
  exact hmul (Submodule.mul_mem_mul ha hb)

/-- The quantum plane is graded by total degree, with finite monomial bases in each degree. -/
instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule q) where
  one_mem := by
    simpa only [zero_add, basis_zero_zero] using basis_mem_homogeneousSubmodule q 0 0
  mul_mem := by
    intro n m a b ha hb
    exact mul_mem_homogeneousSubmodule q ha hb
  toDecomposition := by
    apply DirectSum.IsInternal.chooseDecomposition
    have h : homogeneousSubmodule q =
        fun n => Submodule.span R (basis q '' {p : ℕ × ℕ | p.1 + p.2 = n}) :=
      funext (homogeneousSubmodule_eq_span q)
    rw [h]
    exact (basis q).isInternal_span_image_fiber fun p => p.1 + p.2

/-- The decomposition places an ordered monomial in its total-degree summand. -/
@[simp]
theorem decompose_basis (j k : ℕ) :
    DirectSum.decompose (homogeneousSubmodule q) (basis q (j, k)) =
      DirectSum.of (fun n => homogeneousSubmodule q n) (j + k)
        ⟨basis q (j, k), basis_mem_homogeneousSubmodule q j k⟩ :=
  DirectSum.decompose_of_mem _ (basis_mem_homogeneousSubmodule q j k)

/-- The generator `x` is homogeneous of degree one. -/
theorem x_mem_homogeneousSubmodule : x q ∈ homogeneousSubmodule q 1 := by
  rw [x_eq_basis]
  exact basis_mem_homogeneousSubmodule q 0 1

/-- The generator `y` is homogeneous of degree one. -/
theorem y_mem_homogeneousSubmodule : y q ∈ homogeneousSubmodule q 1 := by
  rw [y_eq_basis]
  exact basis_mem_homogeneousSubmodule q 1 0

end TauCeti.QuantumPlane
