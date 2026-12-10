/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.ParahoricIndex
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms

/-!
# Edge Hecke operators for Frobenius cycles

The edges at a target class are indexed by the left cosets of the two-block parahoric.
`EdgeCoordinates.originEquiv` reindexes the same edges by their origin class and coset.
Each edge has an origin class and a change of basis at either end. In coordinates the edge
operator adds the depth-scaled contributions from all incoming edges, allowing a separate
invertible action on the remaining tensor factor. The halfway formula splits the depth powers
between both ends of the edge; with adjoint weights it expresses the origin contribution using
the representation of the transposed change of basis.

The edge coordinates and operator follow `New.EdgeCoordinates` and
`New.FrobeniusCycle.edgeHeckeOperator` in
`New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open IsLocalRing Matrix
open scoped Kronecker

namespace TauCeti.FrobeniusCycle

/-- The left cosets of the two-block parahoric with split at `r`. -/
abbrev ParahoricCosets (W : Type*) [CommRing W] [IsLocalRing W] (k r : ℕ) :=
  GL (Fin k) W ⧸ parahoricSubgroup (GeneralLinear.twoBlockLabel (k := k) r) (maximalIdeal W)

/-- A finite residue field gives a finite set of parahoric cosets. -/
instance {W : Type*} [CommRing W] [IsLocalRing W] [Finite (ResidueField W)]
    {k r : ℕ} : Finite (ParahoricCosets W k r) := by
  -- Mathlib defines `ResidueField W` as the quotient by `maximalIdeal W`.
  let : Finite (W ⧸ maximalIdeal W) := ‹Finite (ResidueField W)›
  exact Subgroup.finite_quotient_of_finiteIndex

/-- Coordinates for the edges between classes in `X`. An edge is specified by its target class
and parahoric coset. The target changes of basis are inverses of coset representatives, and
at each origin distinct edges have distinct cosets of their inverse-transpose changes of basis.
The invertible matrix `extra` acts on the tensor factor with coordinates `H`. -/
@[ext]
structure EdgeCoordinates (W R X H : Type*) [CommRing W] [IsLocalRing W] [CommRing R]
    [Fintype H] [DecidableEq H] (k r : ℕ) where
  /-- The origin class of an edge. -/
  origin : X × ParahoricCosets W k r → X
  /-- The change of basis at its origin. -/
  originChange : X × ParahoricCosets W k r → GL (Fin k) W
  /-- The target change of basis, depending only on the parahoric coset. -/
  targetChange : ParahoricCosets W k r → GL (Fin k) W
  /-- The inverse target change of basis represents the specified coset. -/
  targetChange_inv_mk : ∀ b, (QuotientGroup.mk (targetChange b)⁻¹ : ParahoricCosets W k r) = b
  /-- The action on the remaining coefficient factor. -/
  extra : X × ParahoricCosets W k r → GL H R
  /-- The class and coset at the origin distinguish the edges. -/
  origin_prodMk_inverseTranspose_injective : Function.Injective fun e ↦ (origin e,
    (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose (originChange e)) :
      ParahoricCosets W k r))

namespace EdgeCoordinates

variable {W R X H : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [Fintype H] [DecidableEq H]
  {k r N : ℕ} (C : EdgeCoordinates W R X H k r) (T : FrobeniusCycle W R N)

attribute [simp] EdgeCoordinates.targetChange_inv_mk

/-- Reindex the edges by their origin class and the coset of the inverse transpose of the
change of basis at that class. Finiteness of `X` and of the cosets ensures every pair occurs. -/
noncomputable def originEquiv [Finite X] [Finite (ParahoricCosets W k r)] :
    X × ParahoricCosets W k r ≃ X × ParahoricCosets W k r :=
  Equiv.ofBijective _ ⟨C.origin_prodMk_inverseTranspose_injective,
    Finite.injective_iff_surjective.mp C.origin_prodMk_inverseTranspose_injective⟩

/-- The origin indexing sends an edge to its origin class and inverse-transpose coset. -/
@[simp]
theorem originEquiv_apply [Finite X] [Finite (ParahoricCosets W k r)]
    (e : X × ParahoricCosets W k r) :
    C.originEquiv e = (C.origin e,
      (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose (C.originChange e)) :
        ParahoricCosets W k r)) := (rfl)

/-- The block carrying coefficient vectors along `e`. Its Frobenius-cycle factor is the
transpose of the product of the origin action, the `p`-depth scaling and the target action,
in that order. -/
noncomputable def edgeHeckeBlock (n : ℕ) (e : X × ParahoricCosets W k r) :
    Matrix (Exponent N k n × H) (Exponent N k n × H) R := by
  classical
  exact (T.letterRep n (C.originChange e) * diagonal (fun β ↦ (T.p : R) ^ T.depth r β.val) *
    T.letterRep n (C.targetChange e.2))ᵀ ⊗ₖ (C.extra e : Matrix H H R)

/-- The matrix formula for an individual edge contribution. -/
theorem edgeHeckeBlock_def (n : ℕ) (e : X × ParahoricCosets W k r)
    [DecidableEq (Exponent N k n)] :
    C.edgeHeckeBlock T n e =
      (T.letterRep n (C.originChange e) * diagonal (fun β ↦ (T.p : R) ^ T.depth r β.val) *
        T.letterRep n (C.targetChange e.2))ᵀ ⊗ₖ (C.extra e : Matrix H H R) := by
  unfold edgeHeckeBlock
  congr
  exact Subsingleton.elim _ _

/-- The edge Hecke operator on functions on `X` with values indexed by a Frobenius exponent
and a coordinate in `H`. At each target, sum the contributions of its parahoric cosets. -/
noncomputable def edgeHeckeOperator (n : ℕ) :
    (X → Exponent N k n × H → R) →ₗ[R] (X → Exponent N k n × H → R) :=
  LinearMap.pi fun x ↦ ∑ᶠ b : ParahoricCosets W k r,
    (C.edgeHeckeBlock T n (x, b)).mulVecLin.comp (LinearMap.proj (C.origin (x, b)))

/-- The value of the Hecke operator is the sum of the blocks applied to the values at the
origins of its incoming edges. -/
@[simp]
theorem edgeHeckeOperator_apply {n : ℕ} (F : X → Exponent N k n × H → R) (x : X) :
    C.edgeHeckeOperator T n F x = ∑ᶠ b : ParahoricCosets W k r,
      C.edgeHeckeBlock T n (x, b) *ᵥ F (C.origin (x, b)) := by
  let := T.finite_residueField
  let := Fintype.ofFinite (ParahoricCosets W k r)
  simp [edgeHeckeOperator, finsum_eq_sum_of_fintype]

/-- Split the depth scaling of an edge into its two halfway factors. If the weights intertwine
transpose with the action of the transposed origin change of basis, multiplying the input by
these weights moves the origin action before the first depth scaling. -/
theorem edgeHeckeBlock_mul_diagonal_kronecker_one {n : ℕ}
    [DecidableEq (Exponent N k n)] (e : X × ParahoricCosets W k r) (b : Exponent N k n → R)
    (hb : (T.letterRep n (C.originChange e))ᵀ * diagonal b =
      diagonal b * T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ (C.originChange e)).unop) :
    let D := diagonal (fun β : Exponent N k n ↦ T.w ^ T.depth r β.val)
    C.edgeHeckeBlock T n e * (diagonal b ⊗ₖ (1 : Matrix H H R)) =
      (((T.letterRep n (C.targetChange e.2))ᵀ * D * diagonal b) ⊗ₖ (C.extra e : Matrix H H R)) *
        ((D * T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ (C.originChange e)).unop) ⊗ₖ
          (1 : Matrix H H R)) := by
  classical
  dsimp only
  have hD : diagonal (fun β : Exponent N k n ↦ (T.p : R) ^ T.depth r β.val) =
      diagonal (fun β ↦ T.w ^ T.depth r β.val) * diagonal (fun β ↦ T.w ^ T.depth r β.val) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext β
    rw [← mul_pow, ← sq, T.w_sq]
  rw [edgeHeckeBlock_def, transpose_mul, transpose_mul, diagonal_transpose, hD,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [mul_one, mul_assoc, hb]
  have swap (A : Matrix (Exponent N k n) (Exponent N k n) R) :
      (diagonal fun β ↦ T.w ^ T.depth r β.val) * (diagonal b * A) =
        diagonal b * ((diagonal fun β ↦ T.w ^ T.depth r β.val) * A) := by
    rw [← mul_assoc, (commute_diagonal _ _).eq, mul_assoc]
  rw [swap]

/-- On input multiplied by the diagonal adjoint weights, first restrict to the origins:
apply the transposed change of basis and one halfway scaling. Then apply the weights, the
second scaling and the target change of basis, and sum over the target's cosets. -/
theorem edgeHeckeOperator_apply_diagonal_kronecker_one_mulVec {n : ℕ}
    [DecidableEq (Exponent N k n)] (b : Exponent N k n → R)
    (hb : ∀ e : X × ParahoricCosets W k r,
      (T.letterRep n (C.originChange e))ᵀ * diagonal b =
        diagonal b * T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ (C.originChange e)).unop)
    (F : X → Exponent N k n × H → R) (x : X) :
    let D := diagonal (fun β : Exponent N k n ↦ T.w ^ T.depth r β.val)
    C.edgeHeckeOperator T n (fun y ↦ (diagonal b ⊗ₖ (1 : Matrix H H R)) *ᵥ F y) x =
      ∑ᶠ c : ParahoricCosets W k r,
        let e := (x, c)
        (((T.letterRep n (C.targetChange c))ᵀ * D * diagonal b) ⊗ₖ (C.extra e : Matrix H H R)) *ᵥ
          (((D * T.letterRep n (GeneralLinearGroup.transposeMulEquiv _ (C.originChange e)).unop) ⊗ₖ
            (1 : Matrix H H R)) *ᵥ F (C.origin e)) := by
  dsimp only
  rw [edgeHeckeOperator_apply]
  refine finsum_congr fun c ↦ ?_
  rw [mulVec_mulVec, C.edgeHeckeBlock_mul_diagonal_kronecker_one T (x, c) b (hb (x, c)),
    ← mulVec_mulVec]

end EdgeCoordinates

end TauCeti.FrobeniusCycle
