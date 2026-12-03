/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted pieces of the rank-one Heisenberg Fock space

The creation generator with index i has weight i + 1. These weights differ from
ordinary symmetric-algebra degree. The canonical polynomial coordinates define
finite weight pieces on the existing Fock carrier, with dimensions 1, 1, 2, 3, 5
in weights zero through four.

The finite-exponent injection and dimension calculation adapt Fedor K. Popov's
HeisenbergGrading and HeisenbergStructure formalization, revision faedf8eb.
The source VOA project credits Fedor K. Popov and Leonardo Rastelli.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable (R : Type*) [CommRing R]

/-- The weight-w piece of the rank-one Fock space, with creation index i of weight i + 1. -/
def rankOneWeightPiece (w : ℕ) : Submodule R (HeisenbergFockSpace R R) :=
  Submodule.comap
    (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearMap
    (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w)

/-- A state has weight w exactly when its canonical polynomial coordinates have that weight. -/
@[simp]
theorem mem_rankOneWeightPiece {w : ℕ} {p : HeisenbergFockSpace R R} :
    p ∈ rankOneWeightPiece R w ↔
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) p).IsWeightedHomogeneous
          Nat.succ w := by
  rw [rankOneWeightPiece, Submodule.mem_comap,
    MvPolynomial.mem_weightedHomogeneousSubmodule]
  rfl

/-- The weight pieces form an internal direct sum of the rank-one Fock space. -/
theorem isInternal_rankOneWeightPiece :
    DirectSum.IsInternal (rankOneWeightPiece R) := by
  unfold rankOneWeightPiece
  simp_rw [Submodule.comap_equiv_eq_map_symm]
  exact MvPolynomial.WeightedHomogeneousSubmodule.isInternal_map Nat.succ
    (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).symm

/-- Every rank-one Fock state has a unique finite decomposition into weight pieces. -/
instance : DirectSum.Decomposition (rankOneWeightPiece R) :=
  (isInternal_rankOneWeightPiece R).chooseDecomposition

/-- Products of rank-one Fock states add their creation weights. -/
instance : SetLike.GradedMonoid (rankOneWeightPiece R) := by
  unfold rankOneWeightPiece
  simp_rw [Submodule.comap_equiv_eq_map_symm]
  exact MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid_map Nat.succ
    (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).symm

/-- The vacuum belongs to the weight-zero piece. -/
theorem one_mem_rankOneWeightPiece :
    (1 : HeisenbergFockSpace R R) ∈ rankOneWeightPiece R 0 := by
  rw [mem_rankOneWeightPiece, map_one]
  exact MvPolynomial.isWeightedHomogeneous_one R Nat.succ

/-- The creation generator with index i has weight i + 1. -/
theorem ι_single_mem_rankOneWeightPiece (i : ℕ) :
    SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single i 1) ∈ rankOneWeightPiece R (i + 1) := by
  rw [mem_rankOneWeightPiece]
  have he :
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)))
          (SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single i 1)) = MvPolynomial.X i := by
    simpa only [Finsupp.coe_basisSingleOne] using
      SymmetricAlgebra.equivMvPolynomial_ι_apply
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) i
  rw [he]
  exact MvPolynomial.isWeightedHomogeneous_X (R := R) Nat.succ i

/-- Multiplying a weight-m state by a weight-n state gives weight m + n. -/
theorem mul_mem_rankOneWeightPiece {m n : ℕ} {p q : HeisenbergFockSpace R R}
    (hp : p ∈ rankOneWeightPiece R m) (hq : q ∈ rankOneWeightPiece R n) :
    p * q ∈ rankOneWeightPiece R (m + n) := by
  rw [mem_rankOneWeightPiece] at hp hq ⊢
  rw [map_mul]
  exact hp.mul hq

/-- Each rank-one Fock weight piece is finitely generated over its coefficient ring. -/
instance (w : ℕ) : Module.Finite R (rankOneWeightPiece R w) := by
  classical
  let := (Finsupp.finite_natSucc_weight_eq w).fintype
  let e := (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearEquiv.ofSubmodule'
      (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w)
  have : Module.Finite R (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w) := by
    rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
    exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R
      {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w})
  unfold rankOneWeightPiece
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

variable [Nontrivial R]

/-- The rank of a weight piece counts finite exponent vectors with that weighted sum. -/
theorem finrank_rankOneWeightPiece (w : ℕ) :
    Module.finrank R (rankOneWeightPiece R w) =
      Nat.card ↥{d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} := by
  let e := (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearEquiv.ofSubmodule'
      (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w)
  unfold rankOneWeightPiece
  rw [e.finrank_eq, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport R
    {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w})

/-- The rank-one Fock weight-0 piece has rank 1. -/
theorem finrank_rankOneWeightPiece_zero :
    Module.finrank R (rankOneWeightPiece R 0) = 1 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (Finsupp.natSuccWeightEquiv 0),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-1 piece has rank 1. -/
theorem finrank_rankOneWeightPiece_one :
    Module.finrank R (rankOneWeightPiece R 1) = 1 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (Finsupp.natSuccWeightEquiv 1),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-2 piece has rank 2. -/
theorem finrank_rankOneWeightPiece_two :
    Module.finrank R (rankOneWeightPiece R 2) = 2 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (Finsupp.natSuccWeightEquiv 2),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-3 piece has rank 3. -/
theorem finrank_rankOneWeightPiece_three :
    Module.finrank R (rankOneWeightPiece R 3) = 3 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (Finsupp.natSuccWeightEquiv 3),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-4 piece has rank 5. -/
theorem finrank_rankOneWeightPiece_four :
    Module.finrank R (rankOneWeightPiece R 4) = 5 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (Finsupp.natSuccWeightEquiv 4),
    Nat.card_eq_fintype_card]
  decide

end TauCeti.HeisenbergFockSpace
