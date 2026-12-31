/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.GroupTheory.FiniteAbelian.Hall.Algebra
import TauCeti.Combinatorics.Young.Partitions.Dominance
import TauCeti.LinearAlgebra.Basis.OfTriangular

/-!
# The Hall algebra of finite abelian `p`-groups as a graded commutative ring

For a prime `p`, the Hall numbers `G^λ_{μν}(p)` of finite abelian `p`-groups are the structure
constants of a commutative ring, the Hall algebra: the free abelian group on the classes `u_λ`, with
`u_μ u_ν = ∑_λ G^λ_{μν}(p) u_λ`. This file bundles it as the type `TauCeti.PGroupHallAlgebra p`.
The ring axioms are the symmetry and associativity of Hall numbers, in the form of the laws of the
bilinear map `TauCeti.hallMul p`.

The ring is graded by the size `|λ|`, because the order of a group is the product of the orders of a
subgroup and of its quotient. The part of degree `n` is free on the partitions of `n`. By the
unitriangularity of column products (`TauCeti.elementaryProduct_unitriangular`), it has as a
second basis the products `e_λ = u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` of classes of elementary abelian
groups along the columns of the partitions `λ` of `n`.

The name distinguishes this ring from `TauCeti.HallAlgebra k`, the ring of complex functions on the
similarity classes of square matrices over a field `k`.

## Main definitions

* `TauCeti.PGroupHallAlgebra p`: the Hall algebra of finite abelian `p`-groups, a commutative ring
  for `p` prime.
* `TauCeti.PGroupHallAlgebra.basis p`: the basis of the classes `u_λ`. Its `repr` gives the
  coefficients of an element.
* `TauCeti.PGroupHallAlgebra.homogeneousSubmodule p n`: the part of degree `n`. These form a
  grading of the ring.
* `TauCeti.PGroupHallAlgebra.homogeneousBasis p n`: the basis of the part of degree `n` given by the
  classes `u_λ`, `λ` a partition of `n`.
* `TauCeti.PGroupHallAlgebra.columnBasis p n`: the basis of the part of degree `n` given by the
  column products `e_λ`, `λ` a partition of `n`.

## Main results

* `TauCeti.PGroupHallAlgebra.basis_mul_basis`: `u_μ u_ν = ∑_β G^β_{μν}(p) u_β`, the sum running over
  the partitions `β` of `|μ| + |ν|`.
* `TauCeti.PGroupHallAlgebra.repr_mul`: the coefficients of a product are given by
  `TauCeti.hallMul p`.
* `TauCeti.PGroupHallAlgebra.coe_columnBasis`: the vectors of `columnBasis p n` are the products
  `e_λ` in the ring.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II, §2.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6.
-/

public section

open Finsupp Module

namespace TauCeti

/-- The **Hall algebra** of finite abelian `p`-groups: the free abelian group on the classes of
finite abelian `p`-groups. For `p` prime it is a commutative ring, whose structure constants are the
Hall numbers `G^λ_{μν}(p)` (`TauCeti.PGroupHallAlgebra.basis_mul_basis`). -/
def PGroupHallAlgebra (_p : ℕ) : Type :=
  FinAbPGroupClass →₀ ℤ

namespace PGroupHallAlgebra

noncomputable instance (p : ℕ) : AddCommGroup (PGroupHallAlgebra p) :=
  inferInstanceAs (AddCommGroup (FinAbPGroupClass →₀ ℤ))

/-- The basis of the Hall algebra given by the classes `u_λ`. The coefficient of `u_λ` in `x` is
`(basis p).repr x λ`. -/
noncomputable def basis (p : ℕ) : Basis FinAbPGroupClass ℤ (PGroupHallAlgebra p) :=
  .ofRepr (AddEquiv.refl (FinAbPGroupClass →₀ ℤ)).toIntLinearEquiv

variable {p : ℕ}

noncomputable instance : Mul (PGroupHallAlgebra p) :=
  ⟨fun x y ↦ (basis p).repr.symm (hallMul p ((basis p).repr x) ((basis p).repr y))⟩

noncomputable instance : One (PGroupHallAlgebra p) :=
  ⟨basis p 0⟩

/-- The coefficients of a product in the Hall algebra are given by the Hall product
`TauCeti.hallMul p` of the coefficients of the factors. -/
@[simp]
theorem repr_mul (x y : PGroupHallAlgebra p) :
    (basis p).repr (x * y) = hallMul p ((basis p).repr x) ((basis p).repr y) :=
  (basis p).repr.apply_symm_apply _

/-- The class `u_∅` of the trivial group is the unit of the Hall algebra. -/
@[simp]
theorem basis_zero : basis p 0 = 1 :=
  (rfl)

/-- The unit of the Hall algebra has coefficient `1` at the class of the trivial group, and `0`
elsewhere. -/
@[simp]
theorem repr_one : (basis p).repr 1 = single 0 1 := by
  rw [← basis_zero, Basis.repr_self]

/-- **The Hall algebra is a commutative ring**, by the symmetry and associativity of Hall
numbers. -/
noncomputable instance [Fact p.Prime] : CommRing (PGroupHallAlgebra p) where
  __ := (inferInstance : AddCommGroup (PGroupHallAlgebra p))
  left_distrib x y z := (basis p).repr.injective (by simp)
  right_distrib x y z := (basis p).repr.injective (by simp)
  zero_mul x := (basis p).repr.injective (by simp)
  mul_zero x := (basis p).repr.injective (by simp)
  mul_assoc x y z := (basis p).repr.injective (by simp [hallMul_assoc (Fact.out : p.Prime)])
  one_mul x := (basis p).repr.injective (by simp [(Fact.out : p.Prime).one_lt])
  mul_one x := (basis p).repr.injective (by simp [(Fact.out : p.Prime).one_lt])
  mul_comm x y := (basis p).repr.injective <| by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [repr_mul, repr_mul, hallMul_comm]

/-- **The Hall numbers are the structure constants of the Hall algebra**:
`u_μ u_ν = ∑_β G^β_{μν}(p) u_β`, the sum running over the partitions `β` of `|μ| + |ν|`. -/
theorem basis_mul_basis (mu nu : FinAbPGroupClass) :
    basis p mu * basis p nu =
      ∑ β : Nat.Partition (mu.1 + nu.1), hallCoeff p ⟨_, β⟩ mu nu • basis p ⟨_, β⟩ := by
  refine (basis p).repr.injective ?_
  simp only [repr_mul, Basis.repr_self, hallMul_single_single, map_sum, map_nsmul, smul_single,
    nsmul_eq_mul, mul_one, one_mul]

/-- The coefficient of `u_λ` in `u_μ u_ν` is the Hall number `G^λ_{μν}(p)`. -/
theorem repr_basis_mul_basis (hp : 1 < p) (mu nu lam : FinAbPGroupClass) :
    (basis p).repr (basis p mu * basis p nu) lam = hallCoeff p lam mu nu := by
  simp [hp]

/-! ### The grading by size -/

/-- The part of degree `n` of the Hall algebra: the elements whose coefficients vanish at the
classes of size different from `n`. -/
noncomputable def homogeneousSubmodule (p n : ℕ) : Submodule ℤ (PGroupHallAlgebra p) :=
  (InternalGrading.ofBasis (basis p) Sigma.fst).piece n

/-- An element has degree `n` when its coefficients are nonzero only at classes of size `n`. -/
theorem mem_homogeneousSubmodule_iff {n : ℕ} {x : PGroupHallAlgebra p} :
    x ∈ homogeneousSubmodule p n ↔ ∀ A, (basis p).repr x A ≠ 0 → A.1 = n :=
  InternalGrading.mem_ofBasis_piece_iff

/-- The class `u_λ` has degree `|λ|`. -/
theorem basis_mem_homogeneousSubmodule (p : ℕ) (A : FinAbPGroupClass) :
    basis p A ∈ homogeneousSubmodule p A.1 :=
  InternalGrading.basis_mem_ofBasis_piece _ _ A

/-- The decomposition of an element of the Hall algebra into its homogeneous parts. -/
noncomputable instance : DirectSum.Decomposition (homogeneousSubmodule p) :=
  inferInstanceAs (DirectSum.Decomposition (InternalGrading.ofBasis (basis p) Sigma.fst).piece)

/-- The part of degree `n` of an element keeps exactly its coefficients at the classes of
size `n`. -/
@[simp]
theorem repr_decompose_apply (x : PGroupHallAlgebra p) (n : ℕ) (A : FinAbPGroupClass) :
    (basis p).repr (DirectSum.decompose (homogeneousSubmodule p) x n) A =
      if A.1 = n then (basis p).repr x A else 0 :=
  (basis p).repr_decompose_apply (basis_mem_homogeneousSubmodule p) x n A

/-- The basis of the part of degree `n` of the Hall algebra given by the classes `u_λ`, `λ` a
partition of `n`. -/
noncomputable def homogeneousBasis (p n : ℕ) :
    Basis n.Partition ℤ (homogeneousSubmodule p n) :=
  ((basis p).decompositionPiece Sigma.fst (homogeneousSubmodule p)
    (basis_mem_homogeneousSubmodule p) n).reindex (Equiv.sigmaSubtype n)

/-- The basis of the part of degree `n` consists of the classes of size `n`. -/
@[simp]
theorem coe_homogeneousBasis (p n : ℕ) (lam : n.Partition) :
    (homogeneousBasis p n lam : PGroupHallAlgebra p) = basis p ⟨n, lam⟩ := by
  simp [homogeneousBasis, Equiv.sigmaSubtype]

/-- The coefficients of an element of degree `n` in the basis of classes of size `n` are its
coefficients in the Hall algebra. -/
@[simp]
theorem homogeneousBasis_repr_apply (p n : ℕ) (x : homogeneousSubmodule p n) (lam : n.Partition) :
    (homogeneousBasis p n).repr x lam = (basis p).repr x ⟨n, lam⟩ := by
  simp [homogeneousBasis, Equiv.sigmaSubtype]

/-- The Hall algebra is graded by the size of the classes: a product `u_μ u_ν` involves only
classes of size `|μ| + |ν|`. -/
instance [Fact p.Prime] : SetLike.GradedMonoid (homogeneousSubmodule p) where
  one_mem := basis_zero (p := p) ▸ basis_mem_homogeneousSubmodule p 0
  mul_mem m n x y hx hy := by
    rw [mem_homogeneousSubmodule_iff] at hx hy ⊢
    intro A hA
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [repr_mul, hallMul_apply hp] at hA
    obtain ⟨mu, -, hmu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    obtain ⟨nu, -, hnu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmu
    simp only [ne_eq, mul_eq_zero, not_or, Nat.cast_eq_zero] at hnu
    rw [fst_eq_add_of_hallCoeff_ne_zero hp hnu.2, hx mu hnu.1.1, hy nu hnu.1.2]

/-- **The Hall algebra is graded by the size of the classes.** -/
noncomputable instance [Fact p.Prime] : GradedRing (homogeneousSubmodule p) where

/-! ### The basis of column products -/

/-- The product `e_λ` along the columns of `λ` has degree `|λ|`. -/
private theorem repr_symm_elementaryProduct_mem_homogeneousSubmodule (hp : p.Prime)
    (A : FinAbPGroupClass) :
    (basis p).repr.symm (elementaryProduct p A) ∈ homogeneousSubmodule p A.1 := by
  rw [mem_homogeneousSubmodule_iff]
  intro B hB
  rw [LinearEquiv.apply_symm_apply] at hB
  exact ((elementaryProduct_unitriangular hp A).2 B hB).1

/-- The column product `e_λ` is `u_λ` plus a combination of classes `u_β` for which the sum of the
column indices of the cells of `β` is smaller than for `λ`. -/
private theorem elementaryProduct_sub_mem_span (hp : p.Prime) {n : ℕ} (lam : n.Partition) :
    (⟨_, repr_symm_elementaryProduct_mem_homogeneousSubmodule hp ⟨n, lam⟩⟩ :
        homogeneousSubmodule p n) - (1 : ℤ) • homogeneousBasis p n lam ∈
      Submodule.span ℤ (homogeneousBasis p n '' {β |
        ∑ c ∈ (YoungDiagram.ofPartition β).cells, c.2 <
          ∑ c ∈ (YoungDiagram.ofPartition lam).cells, c.2}) := by
  obtain ⟨h1, hdom⟩ := elementaryProduct_unitriangular hp ⟨n, lam⟩
  refine (homogeneousBasis p n).mem_span_image.2 fun β hβ ↦ ?_
  have hne : lam ≠ β := by
    rintro rfl
    simp [h1] at hβ
  have hβ' : elementaryProduct p ⟨n, lam⟩ ⟨n, β⟩ ≠ 0 := by
    simpa [hne] using hβ
  obtain ⟨_, h⟩ := hdom _ hβ'
  exact (Nat.Partition.strictlyDominates_iff.2 ⟨h, hne⟩).sum_cells_snd_lt

/-- **The column products form a basis.** For `p` prime, the part of degree `n` of the Hall algebra
is free on the products `e_λ = u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` of classes of elementary abelian
groups along the columns of `λ`, for `λ` a partition of `n`. -/
noncomputable def columnBasis (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    Basis n.Partition ℤ (homogeneousSubmodule p n) :=
  (homogeneousBasis p n).ofTriangular
    (fun lam ↦ ∑ c ∈ (YoungDiagram.ofPartition lam).cells, c.2) (fun _ ↦ isUnit_one)
    (elementaryProduct_sub_mem_span hp.out)

/-- The coefficients of the vectors of `columnBasis p n` are the column products
`TauCeti.elementaryProduct p λ`. -/
@[simp]
theorem repr_columnBasis [Fact p.Prime] (n : ℕ) (lam : n.Partition) :
    (basis p).repr (columnBasis p n lam) = elementaryProduct p ⟨n, lam⟩ := by
  simp [columnBasis]

/-- The vectors of `columnBasis p n` are the products `e_λ = u_{(1^{λ'_1})} u_{(1^{λ'_2})} ⋯` in the
Hall algebra, over the parts of the conjugate partition of `λ`. -/
theorem coe_columnBasis [Fact p.Prime] (n : ℕ) (lam : n.Partition) :
    (columnBasis p n lam : PGroupHallAlgebra p) =
      (lam.conjugate.parts.map fun c ↦ basis p (FinAbPGroupClass.columnClass c)).prod := by
  have h (l : List ℕ) :
      (basis p).repr (l.map fun c ↦ basis p (FinAbPGroupClass.columnClass c)).prod =
        columnProduct p l := by
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.map_cons, List.prod_cons, mul_comm, repr_mul, ih, Basis.repr_self,
        columnProduct_cons Fact.out]
  refine (basis p).repr.injective ?_
  conv_rhs => rw [← lam.conjugate.parts.sort_eq (· ≥ ·)]
  rw [repr_columnBasis, elementaryProduct_eq_columnProduct, Multiset.map_coe, Multiset.prod_coe, h]

end PGroupHallAlgebra

end TauCeti
