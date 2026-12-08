/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.Tropical
public import TauCeti.Algebra.Cluster.YSeed.Points
public import TauCeti.Algebra.Cluster.YSeed.Word
public import TauCeti.Algebra.Cluster.ExchangeMatrix.FrozenSupport

import TauCeti.Algebra.Order.Ring.PosPart.Mul

import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Tactic.Linarith

/-!
# Tropical coefficients and finite-support extended exchange matrices

A tropical coefficient is a finitely supported integer exponent vector. Reading these
vectors as frozen columns identifies Y-seeds over `Trop J` with extended exchange matrices
on `K ⊕ J` whose frozen columns have finite support. The principal matrix and its chosen
symmetrizer are retained. The mutable and frozen index types can both be infinite.

The correspondence intertwines coefficient mutation with extended exchange-matrix mutation.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §2, the tropical coefficient
  and extended exchange-matrix presentations of geometric type.
-/

public section

namespace TauCeti

variable {K K' J J' : Type*}

namespace ExchangeMatrix

/-- Recover a tropical Y-seed from a finite-support extended matrix, retaining the chosen
principal symmetrizer. -/
noncomputable def toTropicalYSeed
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) : YSeed K (Trop J) where
  coefficient k := InfTropical.ofAdd (B.frozenColumn h k)
  exchangeMatrix := B.principal

@[simp]
theorem toTropicalYSeed_coefficient
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) (k : K) :
    (B.toTropicalYSeed h).coefficient k = InfTropical.ofAdd (B.frozenColumn h k) :=
  (rfl)

theorem toAdd_toTropicalYSeed_coefficient
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) (k : K) (j : J) :
    ((B.toTropicalYSeed h).coefficient k).toAdd j = B.matrix (Sum.inr j) k := by
  simp

@[simp]
theorem toTropicalYSeed_exchangeMatrix
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) : (B.toTropicalYSeed h).exchangeMatrix = B.principal :=
  (rfl)

/-- A matrix's tropical coefficient is the finite product of frozen generators to the
entries of its frozen exponent column. -/
theorem toTropicalYSeed_coefficient_eq_prod_generator
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) (k : K) :
    (B.toTropicalYSeed h).coefficient k =
      (B.frozenColumn h k).prod (fun j n ↦ Trop.generator j ^ n) := by
  rw [toTropicalYSeed_coefficient, Trop.ofAdd_eq_prod]

end ExchangeMatrix

namespace YSeed

/-- Adjoin the tropical coefficient exponents as frozen rows of the principal matrix. -/
noncomputable def toExtendedMatrix (s : YSeed K (Trop J)) :
    ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J) where
  matrix := Sum.elim s.exchangeMatrix.matrix (fun j k ↦ (s.coefficient k).toAdd j)
  symmetrizer := s.exchangeMatrix.symmetrizer
  isSkewSymmetrizer := s.exchangeMatrix.isSkewSymmetrizer

@[simp]
theorem toExtendedMatrix_matrix_inl (s : YSeed K (Trop J)) (i k : K) :
    s.toExtendedMatrix.matrix (Sum.inl i) k = s.exchangeMatrix.matrix i k :=
  (rfl)

@[simp]
theorem toExtendedMatrix_matrix_inr (s : YSeed K (Trop J)) (j : J) (k : K) :
    s.toExtendedMatrix.matrix (Sum.inr j) k = (s.coefficient k).toAdd j :=
  (rfl)

@[simp]
theorem toExtendedMatrix_symmetrizer (s : YSeed K (Trop J)) :
    s.toExtendedMatrix.symmetrizer = s.exchangeMatrix.symmetrizer :=
  (rfl)

/-- The matrix presentation of a tropical Y-seed has finitely supported frozen columns. -/
@[simp]
theorem hasFiniteFrozenColumnSupport_toExtendedMatrix (s : YSeed K (Trop J)) :
    s.toExtendedMatrix.HasFiniteFrozenColumnSupport := by
  rw [ExchangeMatrix.hasFiniteFrozenColumnSupport_iff]
  exact fun k ↦ (s.coefficient k).toAdd.hasFiniteSupport

@[simp]
theorem frozenColumn_toExtendedMatrix (s : YSeed K (Trop J))
    (h : s.toExtendedMatrix.HasFiniteFrozenColumnSupport) (k : K) :
    s.toExtendedMatrix.frozenColumn h k = (s.coefficient k).toAdd := by
  ext j
  simp

@[simp]
theorem principal_toExtendedMatrix (s : YSeed K (Trop J)) :
    s.toExtendedMatrix.principal = s.exchangeMatrix := by
  ext : 1
  · ext i k
    simp
  · simp

@[simp]
theorem toTropicalYSeed_toExtendedMatrix (s : YSeed K (Trop J))
    (h : s.toExtendedMatrix.HasFiniteFrozenColumnSupport) :
    s.toExtendedMatrix.toTropicalYSeed h = s := by
  ext : 1
  · funext k
    apply InfTropical.ext
    ext j
    simp
  · exact s.principal_toExtendedMatrix

/-- The selected normalized geometric exchange is the sum of the positive and negative
monomials of the extended matrix column, divided by the old mutable coordinate. -/
theorem pointMutation_self_geometric [Fintype K] [DecidableEq K] [Fintype J]
    {Q : Type*} [CoefficientSemifield Q]
    (s : YSeed K (Trop J)) (z : J → Q) (x : K → Q) (k : K) :
    s.pointMutation (Trop.eval z) k x k =
      ((∏ i : K ⊕ J, Sum.elim x z i ^ (s.toExtendedMatrix.matrix i k)⁺) +
        ∏ i : K ⊕ J, Sum.elim x z i ^ (-s.toExtendedMatrix.matrix i k)⁺) / x k := by
  have heval (a : Trop J) : Trop.eval z a = ∏ j, z j ^ a.toAdd j := by
    conv_lhs => rw [← InfTropical.ofAdd_toAdd a]
    rw [Trop.eval_ofAdd, Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _]
  have hpos : Trop.eval z (s.coefficient k / (s.coefficient k + 1)) =
      ∏ j, z j ^ ((s.coefficient k).toAdd j)⁺ := by
    rw [heval]
    apply Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [InfTropical.toAdd_div, InfTropical.toAdd_add, InfTropical.toAdd_one,
      Finsupp.inf_apply, Finsupp.sub_apply, Finsupp.zero_apply]
    have h := posPart_sub_negPart ((s.coefficient k).toAdd j)
    rw [negPart_eq_neg_inf_zero] at h
    omega
  have hneg : Trop.eval z (s.coefficient k + 1)⁻¹ =
      ∏ j, z j ^ (-(s.coefficient k).toAdd j)⁺ := by
    rw [heval]
    apply Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [InfTropical.toAdd_inv, InfTropical.toAdd_add, InfTropical.toAdd_one,
      Finsupp.inf_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    exact (negPart_eq_neg_inf_zero _).symm
  rw [pointMutation_self, pointExchange_def, CoefficientSemifield.add_div,
    mul_comm (Trop.eval z (s.coefficient k)),
    mul_div_assoc, ← map_div, hpos, div_eq_mul_inv (∏ i, x i ^ (-s.exchangeMatrix.matrix i k)⁺),
    ← map_inv, hneg]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, toExtendedMatrix_matrix_inl,
    toExtendedMatrix_matrix_inr]

/-- Reading tropical exponents intertwines coefficient mutation with the actual extended
matrix mutation. -/
theorem toExtendedMatrix_mutation [DecidableEq K] [DecidableEq J]
    (s : YSeed K (Trop J)) (k : K) :
    (s.mutation k).toExtendedMatrix = s.toExtendedMatrix.mutation k := by
  ext : 1
  · ext i l
    cases i with
    | inl i =>
      simp only [toExtendedMatrix_matrix_inl, mutation_exchangeMatrix,
        ExchangeMatrix.mutation_matrix, matrixMutation_apply,
        toExtendedMatrix_matrix_inl, Function.Embedding.refl_apply, Function.Embedding.inl_apply]
      simp
    | inr j =>
      by_cases hl : l = k
      · subst l
        simp [ExchangeMatrix.mutation_matrix]
      · rw [toExtendedMatrix_matrix_inr, mutation_coefficient_of_ne _ hl]
        simp only [InfTropical.toAdd_mul, InfTropical.toAdd_zpow, InfTropical.toAdd_add,
          InfTropical.toAdd_one, Finsupp.add_apply, Finsupp.smul_apply,
          Finsupp.inf_apply, Finsupp.zero_apply, smul_eq_mul]
        rw [ExchangeMatrix.mutation_matrix, matrixMutation_apply_of_ne (by simp) hl]
        simp only [toExtendedMatrix_matrix_inr, toExtendedMatrix_matrix_inl,
          Function.Embedding.inl_apply]
        have h := posPart_mul_add_neg_mul_inf_zero (s.exchangeMatrix.matrix k l)
          ((s.coefficient k).toAdd j)
        simp only [mul_comm] at h ⊢
        linarith
  · simp [toExtendedMatrix_symmetrizer]

/-- Reading tropical exponents transports a whole normalized mutation word to the extended
exchange-matrix word in the same order. -/
@[simp]
theorem toExtendedMatrix_mutationWord [DecidableEq K] [DecidableEq J]
    (s : YSeed K (Trop J)) (w : List K) :
    (s.mutationWord w).toExtendedMatrix = s.toExtendedMatrix.mutationWord w := by
  rw [mutationWord_eq_foldl, ExchangeMatrix.mutationWord_eq_foldl]
  exact (List.foldl_hom (fun s : YSeed K (Trop J) ↦ s.toExtendedMatrix)
    (fun s k ↦ (s.toExtendedMatrix_mutation k).symm)).symm

/-- Mutable reindexing commutes with the extended-matrix presentation. -/
@[simp]
theorem toExtendedMatrix_reindex (eK : K ≃ K') (s : YSeed K (Trop J)) :
    (reindex eK s).toExtendedMatrix =
      ExchangeMatrix.reindex (row' := Function.Embedding.inl)
        (Equiv.sumCongr eK (Equiv.refl J)) eK (fun _ ↦ by simp) s.toExtendedMatrix := by
  ext : 1
  · ext i k
    cases i <;> simp
  · simp

/-- Relabelling frozen generators relabels precisely the frozen rows, retaining the
principal matrix and its chosen symmetrizer. -/
@[simp]
theorem toExtendedMatrix_map_reindex (eJ : J ≃ J') (s : YSeed K (Trop J)) :
    (s.map (InfTropical.reindex (A := ℤ) eJ).toCoefficientSemifieldHom).toExtendedMatrix =
      ExchangeMatrix.reindex (row' := Function.Embedding.inl)
        (Equiv.sumCongr (Equiv.refl K) eJ) (Equiv.refl K) (fun _ ↦ by simp)
        s.toExtendedMatrix := by
  ext : 1
  · ext i k
    cases i <;> simp
  · simp

end YSeed

namespace ExchangeMatrix

@[simp]
theorem toExtendedMatrix_toTropicalYSeed
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) : (B.toTropicalYSeed h).toExtendedMatrix = B := by
  ext : 1
  · ext i k
    cases i <;>
      simp [YSeed.toExtendedMatrix, toTropicalYSeed, principal_matrix, Sum.elim,
        Matrix.submatrix_apply]
  · simp [YSeed.toExtendedMatrix, toTropicalYSeed]

/-- Tropical Y-seeds are exactly extended exchange matrices with finite frozen columns.
Both sides retain the same chosen principal symmetrizer. -/
noncomputable def tropicalYSeedEquiv :
    YSeed K (Trop J) ≃
      {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J) //
        B.HasFiniteFrozenColumnSupport} where
  toFun s := ⟨s.toExtendedMatrix, s.hasFiniteFrozenColumnSupport_toExtendedMatrix⟩
  invFun B := B.val.toTropicalYSeed B.property
  left_inv s := s.toTropicalYSeed_toExtendedMatrix _
  right_inv B := Subtype.ext (B.val.toExtendedMatrix_toTropicalYSeed B.property)

@[simp]
theorem tropicalYSeedEquiv_apply_val (s : YSeed K (Trop J)) :
    (tropicalYSeedEquiv s).val = s.toExtendedMatrix :=
  (rfl)

/-- Mutable seed relabelling corresponds to relabelling the finite-column-support carrier. -/
@[simp]
theorem tropicalYSeedEquiv_reindex (eK : K ≃ K') (s : YSeed K (Trop J)) :
    tropicalYSeedEquiv (YSeed.reindex eK s) =
      reindexFiniteFrozenColumnSupport eK (Equiv.refl J) (tropicalYSeedEquiv s) := by
  apply Subtype.ext
  simpa only [tropicalYSeedEquiv_apply_val, reindexFiniteFrozenColumnSupport_val] using
    YSeed.toExtendedMatrix_reindex eK s

/-- Frozen generator specialization corresponds to relabelling the frozen carrier indices. -/
@[simp]
theorem tropicalYSeedEquiv_map_reindex (eJ : J ≃ J') (s : YSeed K (Trop J)) :
    tropicalYSeedEquiv (s.map (InfTropical.reindex (A := ℤ) eJ).toCoefficientSemifieldHom) =
      reindexFiniteFrozenColumnSupport (Equiv.refl K) eJ (tropicalYSeedEquiv s) := by
  apply Subtype.ext
  simpa only [tropicalYSeedEquiv_apply_val, reindexFiniteFrozenColumnSupport_val] using
    YSeed.toExtendedMatrix_map_reindex eJ s

@[simp]
theorem tropicalYSeedEquiv_symm_apply
    (B : {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J) //
      B.HasFiniteFrozenColumnSupport}) :
    tropicalYSeedEquiv.symm B = B.val.toTropicalYSeed B.property :=
  (rfl)

@[simp]
theorem tropicalYSeedEquiv_toTropicalYSeed
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h : B.HasFiniteFrozenColumnSupport) : tropicalYSeedEquiv (B.toTropicalYSeed h) = ⟨B, h⟩ := by
  apply Subtype.ext
  exact B.toExtendedMatrix_toTropicalYSeed h

/-- Reading tropical coefficients cancels from equality, independently of the support proofs. -/
@[simp]
theorem toTropicalYSeed_inj
    {B₁ B₂ : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)}
    (h₁ : B₁.HasFiniteFrozenColumnSupport) (h₂ : B₂.HasFiniteFrozenColumnSupport) :
    B₁.toTropicalYSeed h₁ = B₂.toTropicalYSeed h₂ ↔ B₁ = B₂ := by
  constructor
  · intro h
    simpa only [toExtendedMatrix_toTropicalYSeed] using congrArg YSeed.toExtendedMatrix h
  · rintro rfl
    rfl

/-- With finite frozen index type `J`, tropical Y-seeds are equivalent to all extended
exchange matrices on `K ⊕ J` with mutable rows `K`. -/
noncomputable def tropicalYSeedEquivOfFinite [Finite J] :
    YSeed K (Trop J) ≃ ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J) where
  toFun := YSeed.toExtendedMatrix
  invFun B := B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite
  left_inv s := s.toTropicalYSeed_toExtendedMatrix _
  right_inv B := B.toExtendedMatrix_toTropicalYSeed _

@[simp]
theorem tropicalYSeedEquivOfFinite_apply [Finite J] (s : YSeed K (Trop J)) :
    tropicalYSeedEquivOfFinite s = s.toExtendedMatrix :=
  (rfl)

@[simp]
theorem tropicalYSeedEquivOfFinite_symm_apply [Finite J]
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    tropicalYSeedEquivOfFinite.symm B =
      B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite :=
  (rfl)

/-- Converting a matrix mutation back to a tropical Y-seed gives its coefficient mutation. -/
theorem toTropicalYSeed_mutation [DecidableEq K] [DecidableEq J]
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (k : K) (h : (B.mutation k).HasFiniteFrozenColumnSupport) :
    (B.mutation k).toTropicalYSeed h =
      (B.toTropicalYSeed ((B.hasFiniteFrozenColumnSupport_mutation_iff k).mp h)).mutation k := by
  apply (tropicalYSeedEquiv (K := K) (J := J)).injective
  apply Subtype.ext
  simp only [tropicalYSeedEquiv_apply_val]
  rw [toExtendedMatrix_toTropicalYSeed, YSeed.toExtendedMatrix_mutation,
    toExtendedMatrix_toTropicalYSeed]

/-- Inverting the correspondence commutes with simultaneous mutable relabelling and
coefficient specialization along the frozen generator isomorphism. -/
@[simp]
theorem toTropicalYSeed_reindex (eK : K ≃ K') (eJ : J ≃ J')
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (h' : (reindex (row' := Function.Embedding.inl) (Equiv.sumCongr eK eJ) eK
      (fun _ ↦ by simp) B).HasFiniteFrozenColumnSupport) :
    (reindex (row' := Function.Embedding.inl) (Equiv.sumCongr eK eJ) eK
      (fun _ ↦ by simp) B).toTropicalYSeed h' =
      YSeed.reindex eK
        ((B.toTropicalYSeed ((B.hasFiniteFrozenColumnSupport_reindex_iff eK eJ).mp h')).map
          (InfTropical.reindex (A := ℤ) eJ).toCoefficientSemifieldHom) := by
  ext : 1
  · funext k
    apply InfTropical.ext
    ext j
    simp
  · simp

end ExchangeMatrix

namespace YSeed

/-- The extended-matrix presentation determines the entire tropical Y-seed. -/
theorem toExtendedMatrix_injective :
    Function.Injective (toExtendedMatrix (K := K) (J := J)) := by
  intro s t h
  apply (ExchangeMatrix.tropicalYSeedEquiv (K := K) (J := J)).injective
  exact Subtype.ext h

/-- Equality of extended-matrix presentations is exactly equality of tropical Y-seeds. -/
@[simp]
theorem toExtendedMatrix_inj {s t : YSeed K (Trop J)} :
    s.toExtendedMatrix = t.toExtendedMatrix ↔ s = t :=
  toExtendedMatrix_injective.eq_iff

end YSeed

end TauCeti
