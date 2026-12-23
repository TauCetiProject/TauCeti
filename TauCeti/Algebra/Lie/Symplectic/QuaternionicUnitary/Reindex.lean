/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary
import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Exchanging the two blocks of `𝔰𝔭(p, q)`

Exchanging `p` and `q` in both copies of `p ⊕ q` turns the Gram matrix `K` of signature `(2p, 2q)`
into the negative of that of signature `(2q, 2p)`, and keeps the symplectic form. So it carries
`𝔰𝔭(p, q)` onto `𝔰𝔭(q, p)`.

## Main definitions

* `TauCeti.quaternionicUnitaryLieAlgebraComm`: the isomorphism `𝔰𝔭(p, q) ≃ 𝔰𝔭(q, p)`.

## Main results

* `TauCeti.reindex_sumComm_mem_quaternionicUnitaryLieAlgebra_iff`: a matrix is in `𝔰𝔭(p, q)` exactly
  when the matrix with `p` and `q` exchanged is in `𝔰𝔭(q, p)`.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

private theorem reindex_sumComm_mem_quaternionicUnitaryLieAlgebra
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ}
    (hX : X ∈ quaternionicUnitaryLieAlgebra p q) :
    reindex ((Equiv.sumComm p q).sumCongr (.sumComm p q))
        ((Equiv.sumComm p q).sumCongr (.sumComm p q)) X ∈ quaternionicUnitaryLieAlgebra q p := by
  obtain ⟨hB, hC, hD, hk⟩ := mem_quaternionicUnitaryLieAlgebra_iff_forall.mp hX
  have hw (α : (q ⊕ p) ⊕ (q ⊕ p)) :
      quaternionicUnitaryWeight α = -quaternionicUnitaryWeight (α.map Sum.swap Sum.swap) := by
    rcases α with (_ | _) | (_ | _) <;> simp
  refine mem_quaternionicUnitaryLieAlgebra_iff_forall.mpr
    ⟨fun _ _ ↦ hB _ _, fun _ _ ↦ hC _ _, fun _ _ ↦ hD _ _, fun α β ↦ ?_⟩
  rw [hw α, hw β]
  simp only [reindex_apply, submatrix_apply, Equiv.sumCongr_symm, Equiv.sumComm_symm,
    Equiv.sumCongr_apply, Equiv.sumComm_apply]
  linear_combination -hk (α.map Sum.swap Sum.swap) (β.map Sum.swap Sum.swap)

/-- A matrix is in `𝔰𝔭(p, q)` exactly when the matrix with `p` and `q` exchanged, in both copies of
`p ⊕ q`, is in `𝔰𝔭(q, p)`. -/
theorem reindex_sumComm_mem_quaternionicUnitaryLieAlgebra_iff
    {X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ} :
    reindex ((Equiv.sumComm p q).sumCongr (.sumComm p q))
        ((Equiv.sumComm p q).sumCongr (.sumComm p q)) X ∈ quaternionicUnitaryLieAlgebra q p ↔
      X ∈ quaternionicUnitaryLieAlgebra p q :=
  ⟨fun h ↦ by
    have := reindex_sumComm_mem_quaternionicUnitaryLieAlgebra h
    rwa [← Equiv.sumComm_symm p q, ← Equiv.sumCongr_symm, ← reindex_symm,
      Equiv.symm_apply_apply] at this,
    reindex_sumComm_mem_quaternionicUnitaryLieAlgebra⟩

variable (p q) in
/-- The isomorphism `𝔰𝔭(p, q) ≃ 𝔰𝔭(q, p)` exchanging `p` and `q` in both copies of `p ⊕ q`. -/
noncomputable def quaternionicUnitaryLieAlgebraComm :
    quaternionicUnitaryLieAlgebra p q ≃ₗ⁅ℝ⁆ quaternionicUnitaryLieAlgebra q p :=
  (reindexAlgEquiv ℝ ℂ
    ((Equiv.sumComm p q).sumCongr (.sumComm p q))).toLieEquiv.ofSubalgebras _ _ <|
    LieSubalgebra.map_eq_of_mem _
      (fun X hX ↦ by
        rw [AlgEquiv.toLieEquiv_apply, coe_reindexAlgEquiv]
        exact reindex_sumComm_mem_quaternionicUnitaryLieAlgebra hX)
      fun X hX ↦ by
        rw [AlgEquiv.toLieEquiv_symm_apply, symm_reindexAlgEquiv, coe_reindexAlgEquiv,
          Equiv.sumCongr_symm, Equiv.sumComm_symm]
        exact reindex_sumComm_mem_quaternionicUnitaryLieAlgebra hX

/-- The underlying matrix of `quaternionicUnitaryLieAlgebraComm p q X` is that of `X` with `p` and
`q` exchanged in both copies of `p ⊕ q`. -/
@[simp]
theorem coe_quaternionicUnitaryLieAlgebraComm_apply (X : quaternionicUnitaryLieAlgebra p q) :
    (quaternionicUnitaryLieAlgebraComm p q X :
        Matrix ((q ⊕ p) ⊕ (q ⊕ p)) ((q ⊕ p) ⊕ (q ⊕ p)) ℂ) =
      (X : Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ).submatrix
        (Sum.map Sum.swap Sum.swap) (Sum.map Sum.swap Sum.swap) := by
  rw [quaternionicUnitaryLieAlgebraComm, LieEquiv.ofSubalgebras_apply, AlgEquiv.toLieEquiv_apply,
    coe_reindexAlgEquiv, reindex_apply, Equiv.sumCongr_symm, Equiv.sumComm_symm]
  ext α β
  simp only [submatrix_apply, Equiv.sumCongr_apply, Equiv.sumComm_apply]

/-- The inverse of the exchange of `p` and `q` is the exchange of `q` and `p`. -/
@[simp]
theorem quaternionicUnitaryLieAlgebraComm_symm :
    (quaternionicUnitaryLieAlgebraComm p q).symm = quaternionicUnitaryLieAlgebraComm q p := by
  ext X : 2
  rw [quaternionicUnitaryLieAlgebraComm, quaternionicUnitaryLieAlgebraComm,
    LieEquiv.ofSubalgebras_symm_apply, LieEquiv.ofSubalgebras_apply,
    AlgEquiv.toLieEquiv_symm_apply, AlgEquiv.toLieEquiv_apply, symm_reindexAlgEquiv,
    Equiv.sumCongr_symm, Equiv.sumComm_symm]

end TauCeti
