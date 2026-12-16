/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.OuterTensor
public import TauCeti.Algebra.NilHecke.Coinvariant.Dimension
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Data.Nat.Choose.Basic

/-!
# The graded head of a parabolic nilHecke restriction

Splitting the polynomial coinvariants into two blocks preserves total degree, with each
variable in degree two. Over a field, its kernel is the Jacobson radical of the restriction
to `NHₙ ⊗ NHₘ`. Consequently the head inherits a grading, and the existing module equivalence
with the outer tensor product preserves and reflects homogeneous degree.

For the normalized simple modules `L(r)`, whose polynomial grading is shifted down by
`r.choose 2`, the identification has the shift `-nm`: the head of the restriction of
`L(n + m)` is `(L(n) ⊠ L(m))⟨-nm⟩`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for the normalized coinvariant modules and Kato restriction.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open _root_.DirectSum
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- Splitting the coinvariants into two blocks preserves the polynomial grading. -/
theorem splitBlocks_mem_tensorProduct_piece {d : ℤ}
    {q : PolynomialCoinvariant R (Fin (n + m))}
    (hq : q ∈ (coinvariantGrading R (n + m)).piece d) :
    splitBlocks R n m q ∈
      ((coinvariantGrading R n).tensorProduct (coinvariantGrading R m)).piece d := by
  obtain ⟨p, hp, rfl⟩ := mem_coinvariantGrading_piece_iff.1 hq
  rw [splitBlocks_mk, sumTensor_mk]
  apply (hp.rename (v := fun _ ↦ (2 : ℤ)) finSumFinEquiv.symm (fun _ ↦ rfl)).aeval_mem
  intro i
  rcases i with a | b
  · simpa using (coinvariantGrading R n).tmul_mem_tensorProduct (coinvariantGrading R m)
      (mk_mem_coinvariantGrading_piece (isWeightedHomogeneous_X R _ a))
      (SetLike.GradedOne.one_mem : (1 : PolynomialCoinvariant R (Fin m)) ∈
        (coinvariantGrading R m).piece 0)
  · simpa using (coinvariantGrading R n).tmul_mem_tensorProduct (coinvariantGrading R m)
      (SetLike.GradedOne.one_mem : (1 : PolynomialCoinvariant R (Fin n)) ∈
        (coinvariantGrading R n).piece 0)
      (mk_mem_coinvariantGrading_piece (isWeightedHomogeneous_X R _ b))

/-- The splitting map, linear for both nilHecke blocks, has degree zero. -/
theorem isHomogeneous_splitBlocksLinearMap :
    LinearMap.IsHomogeneous (splitBlocksLinearMap R n m)
      (coinvariantGrading R (n + m)).piece
      ((coinvariantGrading R n).tensorProduct (coinvariantGrading R m)).piece 0 := by
  apply LinearMap.isHomogeneous_def.2
  intro d q hq
  simpa using splitBlocks_mem_tensorProduct_piece hq

variable {K : Type*} [Field K]

/-- The Jacobson radical of the parabolic restriction is homogeneous. -/
theorem isHomogeneous_jacobson_tensorProduct :
    SetLike.IsHomogeneous (coinvariantGrading K (n + m)).piece
      (Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m)))) := by
  rw [← ker_splitBlocksLinearMap]
  exact isHomogeneous_splitBlocksLinearMap.isHomogeneous_ker

/-- The inherited grading on the head of the restriction to two nilHecke blocks. -/
def parabolicHeadGrading (K : Type*) [Field K] (n m : ℕ) : InternalGrading K
    (PolynomialCoinvariant K (Fin (n + m)) ⧸
      Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m)))) ℤ :=
  (coinvariantGrading K (n + m)).quotient _ isHomogeneous_jacobson_tensorProduct

/-- The parabolic head grading is the quotient grading by its homogeneous Jacobson radical. -/
theorem parabolicHeadGrading_def :
    parabolicHeadGrading K n m =
      (coinvariantGrading K (n + m)).quotient _ isHomogeneous_jacobson_tensorProduct := (rfl)

/-- A homogeneous head class has a representative of the same polynomial degree. -/
theorem mem_parabolicHeadGrading_piece_iff {d : ℤ} {q : PolynomialCoinvariant K (Fin (n + m)) ⧸
    Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin (n + m)))} :
    q ∈ (parabolicHeadGrading K n m).piece d ↔
      ∃ p ∈ (coinvariantGrading K (n + m)).piece d, Submodule.Quotient.mk p = q :=
  InternalGrading.mem_quotient_piece_iff _ _ _

/-- The head identification with the outer tensor product has degree zero before normalization. -/
theorem isHomogeneous_quotientJacobsonEquivTensorProduct :
    LinearMap.IsHomogeneous (quotientJacobsonEquivTensorProduct K (n := n) (m := m)).toLinearMap
      (parabolicHeadGrading K n m).piece
      ((coinvariantGrading K n).tensorProduct (coinvariantGrading K m)).piece 0 := by
  apply LinearMap.isHomogeneous_def.2
  intro d q hq
  obtain ⟨p, hp, rfl⟩ := mem_parabolicHeadGrading_piece_iff.1 hq
  simpa using splitBlocks_mem_tensorProduct_piece hp

/-- The head equivalence preserves and reflects polynomial degree. -/
@[simp]
theorem quotientJacobsonEquivTensorProduct_mem_piece_iff (d : ℤ) (q) :
    quotientJacobsonEquivTensorProduct K (n := n) (m := m) q ∈
        ((coinvariantGrading K n).tensorProduct (coinvariantGrading K m)).piece d ↔
      q ∈ (parabolicHeadGrading K n m).piece d :=
  isHomogeneous_quotientJacobsonEquivTensorProduct.linearEquiv_mem_piece_iff d q

/-- **The normalized parabolic head has shift `-nm`.** The head of `L(n + m)` is the
outer tensor product of `L(n)` and `L(m)` shifted down by `nm`. The underlying equivalence
is linear for `NHₙ ⊗ NHₘ`; this characterization says that it preserves and reflects the
normalized degrees. Internal grading shifts have the opposite sign to module shifts. -/
theorem quotientJacobsonEquivTensorProduct_mem_normalized_piece_iff (d : ℤ) (q) :
    quotientJacobsonEquivTensorProduct K (n := n) (m := m) q ∈
        (((normalizedCoinvariantModule K n).grading.tensorProduct
          (normalizedCoinvariantModule K m).grading).shift (n * m : ℤ)).piece d ↔
      q ∈ ((parabolicHeadGrading K n m).shift ((n + m).choose 2 : ℤ)).piece d := by
  have hnorm (r : ℕ) : (normalizedCoinvariantModule K r).grading =
      (coinvariantGrading K r).shift (r.choose 2 : ℤ) := by
    simp [normalizedCoinvariantModule]
  have hc' : ((n + m).choose 2 : ℤ) = n.choose 2 + m.choose 2 + (n : ℤ) * m := by
    exact_mod_cast Nat.add_choose_two n m
  rw [hnorm, hnorm, InternalGrading.shift_piece,
    InternalGrading.shift_tensorProduct_shift_piece, InternalGrading.shift_piece,
    InternalGrading.shift_piece]
  have hdeg : d + (n * m : ℤ) + (n.choose 2 + m.choose 2) =
      d + ((n + m).choose 2 : ℤ) := by
    rw [hc']
    ring
  rw [hdeg]
  exact quotientJacobsonEquivTensorProduct_mem_piece_iff _ _

end TauCeti.NilHeckeAlgebra
